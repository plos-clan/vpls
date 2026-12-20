module main

import json2
import modules.project { BuildConfig, Directory, Discovery }
import modules.testkit.io { Memory }
import modules.testkit.protocol { Client }
import hash { sum64_string }
import os
import os.filelock
import rand
import time

enum SemanticTarget {
	imports
	diagnostics
	tuple
	scope
}

const semantic_targets = [
	SemanticTarget.imports,
	.diagnostics,
	.tuple,
	.scope,
]!

struct SemanticState {
mut:
	route ImportRoute
	mask  u32
	tuple MutationSequence
	scope MutationSequence
}

fn (s SemanticState) validate(world &SemanticWorld) ! {
	route := s.route
	count := world.imports.providers.len
	if left := route.left {
		if left < 0 || left >= count { return error('invalid route') }
	}
	if route.right < 0 || route.right >= count {
		return error('invalid provider')
	}
	s.tuple.validate(world.domains.len)!
	s.scope.validate(array_steps.len)!
	if s.mask >> world.diagnostics.len != 0 {
		return error('invalid diagnostic schema')
	}
}

@[heap]
struct SemanticWorld {
	encoding    PositionEncoding
	arch        string
	files       ModuleFiles
	imports     ImportProgram
	diagnostics []DiagnosticProbe
	domains     []EnumType
}

fn (world &SemanticWorld) session(state SemanticState) !&SemanticSession {
	disk := Memory.from_files(world.files)
	config := BuildConfig.from_platform('linux', world.arch)!
	builtin := Directory{'builtin', '/vlib/builtin'}
	source := Discovery{ fs: disk, config: config, implicit: [builtin] }
	client := Client.start(world.encoding.wire, source: source)!
	steps := []SemanticStep{cap: semantic_targets.len}
	trace := SemanticTrace{world, &SemanticState{ ...state }, steps}
	return &SemanticSession{ client: client, trace: trace }
}

struct SemanticStep {
	target SemanticTarget @[required]
	state  SemanticState  @[required]
}

struct SemanticTrace {
	world &SemanticWorld @[required]
	start &SemanticState @[required]
mut:
	steps []SemanticStep
}

fn SemanticTrace.replay(path string) ! {
	trace := json2.decode[SemanticTrace](os.read_file(path)!)!
	trace.validate()!
	mut search := SemanticSearch{}
	search.replay(trace)!
}

fn (t SemanticTrace) validate() ! {
	if t.steps.len == 0 { return error('missing transition') }
	if t.world.domains.any(it.members.len == 0) {
		return error('empty enum domain')
	}
	t.start.validate(t.world)!
	for step in t.steps { step.state.validate(t.world)! }
}

fn (t SemanticTrace) reproduces(failure IError) bool {
	mut search := SemanticSearch{}
	search.replay(t) or { return err.msg() == failure.msg() }
	return false
}

struct SemanticSession {
	client &Client
mut:
	trace   SemanticTrace
	visited u32
	report  ?string
	focus   ?SemanticTarget
}

fn SemanticSession.generate() !&SemanticSession {
	encoding := rand.element(position_encodings)!
	arch := rand.element(['amd64', 'arm64'])!
	mut files := ModuleFiles{}
	imports := files.imports(encoding)!
	probes := files.probes(encoding)!
	count := 2 + rand.intn(5)!
	mut domains := []EnumType{cap: count}
	for slot in 0 .. count { domains << EnumType.generate(slot)! }
	files['/vlib/builtin/builtin.v'] = 'module builtin'
	files['/scope/v.mod'] = 'Module {}'
	files['/scope/main.v'] = 'module main'
	world := &SemanticWorld{
		encoding:    encoding
		arch:        arch
		files:       files
		imports:     imports
		diagnostics: probes
		domains:     domains
	}
	route := ImportRoute{ guard: Predicate.generate(world.arch)! }
	mask := u32(rand.intn(1 << world.diagnostics.len)!)
	tuple := MutationSequence.tuple(world.domains.len)!
	scope := MutationSequence.pipeline()!
	state := SemanticState{route, mask, tuple, scope}
	return world.session(state)
}

fn (mut s SemanticSession) update(uri string, source string) ! {
	ExecutionCoverage.begin()
	if s.client.store.find(uri, .open) == none {
		s.client.open(uri, 1, source)!
		return
	}
	s.client.change(uri, s.trace.steps.len + 1, source)!
}

fn (mut s SemanticSession) check(target SemanticTarget,
	state SemanticState) ! {
	world := s.trace.world
	if target == .scope {
		program := ScopeProgram.generate(state.scope)!
		return program.check(mut s)
	}
	if target == .tuple { return state.tuple.check_tuple(mut s) }
	if target == .imports {
		program := world.imports
		s.update(program.gate, program.source(state.route))!
		return program.verify(mut s.client, state.route)
	}
	probes := DiagnosticProbes(world.diagnostics)
	s.update(probe_schema, probes.schema(state.mask))!
	report := s.client.pull(probe_document, s.report)!
	s.report = report.result_id
	return probes.verify(report, state.mask)
}

fn (s &SemanticSession) next_target() !SemanticTarget {
	if target := s.focus { return target }
	count := semantic_targets.len
	start := rand.intn(count)!
	for offset in 0 .. count {
		slot := (start + offset) % count
		if s.visited & (u32(1) << slot) != 0 { continue }
		return semantic_targets[slot]
	}
	return semantic_targets[start]
}

struct TraceSample {
	trace    SemanticTrace
	features []int
}

struct SemanticSearch {
mut:
	active   ?&SemanticSession
	coverage ExecutionCoverage
	seeds    []TraceSample
	fresh    int
}

fn (mut s SemanticSearch) apply(mut session SemanticSession,
	step SemanticStep) !bool {
	session.trace.steps << step
	bit := u32(1) << int(step.target)
	mut fresh := []int{}
	if session.visited & bit == 0 {
		session.check(step.target, *session.trace.start)!
		s.coverage.observe(mut fresh)
		session.visited |= bit
	}
	session.check(step.target, step.state)!
	s.coverage.observe(mut fresh)
	if fresh.len == 0 { return false }
	s.seeds << TraceSample{session.trace, fresh}
	return true
}

fn (s &SemanticSearch) splice(target SemanticTarget) []int {
	if target !in [.tuple, .scope] || rand.u32() % 4 != 0 { return [] }
	parent := rand.element(s.seeds) or { return [] }
	state := parent.trace.steps.last().state
	plan := if target == .tuple { state.tuple } else { state.scope }
	cut := rand.intn(plan.slots.len) or { return [] }
	return plan.slots[cut..]
}

fn (s &SemanticSearch) mutation(session &SemanticSession) !SemanticStep {
	target := session.next_target()!
	trace := session.trace
	world := trace.world
	suffix := s.splice(target)
	mut state := *trace.start
	if trace.steps.len > 0 { state = trace.steps.last().state }
	if target == .scope {
		state.scope = state.scope.mutate(array_steps.len, suffix)!
	} else if target == .tuple {
		state.tuple = state.tuple.mutate(world.domains.len, suffix)!
	} else if target == .imports {
		state.route = state.route.mutate(world)!
	} else {
		bit := rand.intn(world.diagnostics.len)!
		state.mask ^= u32(1) << bit
	}
	return SemanticStep{target, state}
}

fn (mut s SemanticSearch) session() !&SemanticSession {
	if session := s.active { return session }
	if s.seeds.len == 0 || rand.u32() & 1 == 0 {
		s.fresh++
		return SemanticSession.generate()
	}
	mut parent := rand.element(s.seeds)!
	mut least := s.coverage.rarity(parent.features)
	for _ in 1 .. semantic_targets.len {
		if least == 1 { break }
		candidate := rand.element(s.seeds)!
		rarity := s.coverage.rarity(candidate.features)
		if rarity >= least { continue }
		parent, least = candidate, rarity
	}
	trace := parent.trace
	step := trace.steps.last()
	mut session := trace.world.session(step.state)!
	session.focus = step.target
	return session
}

fn (mut s SemanticSearch) exercise(seed u32) ! {
	rand.seed([seed, seed >> 16])
	mut session := s.session()!
	step := s.mutation(session)!
	sweep := semantic_targets.len
	rotate := rand.u32() % u32(4 * sweep) == 0
	novel := s.apply(mut session, step) or {
		return Campaign.reproduction('semantic', session.trace, err)
	}
	length := session.trace.steps.len
	session.focus = if novel { step.target } else { none }
	stalled := !novel && rotate && length >= sweep
	done := stalled || length >= 8 * sweep
	s.active = if done { none } else { session }
}

fn (mut s SemanticSearch) replay(trace SemanticTrace) ! {
	mut session := trace.world.session(*trace.start)!
	for step in trace.steps { s.apply(mut session, step)! }
}

struct PathSample {
	features []int
	length   int @[required]
	counts   []u64
}

struct ArchivedRun {
	project int            @[required]
	start   &SemanticState @[required]
mut:
	steps []SemanticStep @[required]
	paths []PathSample   @[required]
}

struct SemanticArchive {
	build u64 @[required]
mut:
	worlds []&SemanticWorld @[required]
	runs   []ArchivedRun    @[required]
}

struct ArchiveBuilder {
mut:
	projects map[&SemanticWorld]int
	contents map[string]int
	worlds   []&SemanticWorld
	sessions map[&SemanticState]int
	runs     []ArchivedRun
}

fn (mut b ArchiveBuilder) intern(world &SemanticWorld) int {
	if known := b.projects[world] { return known }
	key := json2.encode(world)
	slot := b.contents[key] or {
		b.contents[key] = b.worlds.len
		b.worlds << world
		b.worlds.len - 1
	}
	b.projects[world] = slot
	return slot
}

fn (mut b ArchiveBuilder) include(seed &TraceSample, hits []u64) {
	trace := seed.trace
	start := trace.start
	slot := b.sessions[start] or {
		world := b.intern(trace.world)
		b.sessions[start] = b.runs.len
		b.runs << ArchivedRun{world, start, trace.steps, []}
		b.runs.len - 1
	}
	mut run := &b.runs[slot]
	length := trace.steps.len
	if length > run.steps.len { run.steps = trace.steps }
	counts := seed.features.map(hits[it])
	run.paths << PathSample{seed.features, length, counts}
}

struct ProjectCorpus {
	path  string
	build u64
mut:
	search &SemanticSearch
	stamp  ?u64
	saved  map[int]u64
}

fn (mut c ProjectCorpus) restore() ! {
	content := os.read_file(c.path) or {
		if os.is_not_exist(err) { return }
		return err
	}
	stamp := sum64_string(content, 0)
	if c.stamp == ?u64(stamp) { return }
	archive := json2.decode[SemanticArchive](content)!
	for run in archive.runs { c.load(archive, run)! }
	c.stamp = stamp
}

fn (mut c ProjectCorpus) load(db &SemanticArchive, run &ArchivedRun) ! {
	world := db.worlds[run.project] or { return error('project') }
	trace := SemanticTrace{world, run.start, run.steps}
	trace.validate()!
	if db.build != c.build {
		c.search.replay(trace) or {
			return Campaign.reproduction('semantic', trace, err)
		}
		return
	}
	for sample in run.paths {
		if sample.length <= 0 || sample.length > trace.steps.len {
			return error('invalid trace prefix')
		}
		fresh := c.merge(sample)!
		if fresh.len == 0 { continue }
		mut prefix := trace
		prefix.steps.trim(sample.length)
		c.search.seeds << TraceSample{prefix, fresh}
	}
}

fn (mut c ProjectCorpus) merge(sample PathSample) ![]int {
	if sample.features.len == 0 { return error('missing features') }
	if sample.features.len != sample.counts.len {
		return error('path counts')
	}
	mut fresh := []int{}
	mut coverage := &c.search.coverage
	for slot, bit in sample.features {
		count := sample.counts[slot]
		if count == 0 { return error('empty path count') }
		valid := bit >= 0 && bit < coverage.hits.len
		if !valid { return error('invalid coverage feature') }
		if coverage.hits[bit] == 0 { fresh << bit }
		previous := c.saved[bit]
		if count <= previous { continue }
		coverage.hits[bit] += count - previous
		c.saved[bit] = count
	}
	return fresh
}

fn (mut c ProjectCorpus) save() ! {
	path := c.path
	os.mkdir_all(os.dir(path))!
	sidecar := '${path}.lock'
	mut file := os.open_append(sidecar)!
	file.close()
	mut guard := filelock.new_file(sidecar)
	guard.acquire()!
	defer { guard.release() }
	c.restore()!
	search := c.search
	mut writer := ArchiveBuilder{}
	hits := search.coverage.hits
	for seed in search.seeds { writer.include(seed, hits) }
	archive := SemanticArchive{c.build, writer.worlds, writer.runs}
	content := json2.encode(archive)
	temp := '${path}.${os.getpid()}.${time.sys_mono_now()}.tmp'
	defer { os.rm(temp) or {} }
	os.write_file(temp, content)!
	os.rename(temp, path)!
	c.stamp = sum64_string(content, 0)
	for seed in search.seeds {
		for bit in seed.features { c.saved[bit] = hits[bit] }
	}
}
