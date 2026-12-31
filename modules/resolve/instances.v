module resolve

import modules.hir { Occurrence, SymbolId }
import modules.sequence { partition_point, sort_unique }
import modules.vfs { FileId }

struct BoundUse {
	symbol SymbolId
	use    Occurrence
}

fn (a BoundUse) < (b BoundUse) bool {
	if a.symbol == b.symbol { return a.use < b.use }
	return a.symbol < b.symbol
}

pub type ReferenceIndex = []BoundUse

pub fn (uses ReferenceIndex) cache_cost() uint {
	return uint(uses.cap) * sizeof(BoundUse)
}

pub fn (uses ReferenceIndex) collect(id SymbolId, mut out []Occurrence) {
	before := fn (hit BoundUse, symbol SymbolId) bool {
		return hit.symbol < symbol
	}
	start := partition_point(uses, id, before)
	for hit in uses[start..] {
		if hit.symbol != id { break }
		out << hit.use
	}
}

struct Instances {
	callers ReferenceIndex
	targets Relations[vfs.FileId, hir.SymbolId]
}

fn Instances.index(mut hits []BoundUse) Instances {
	sort_unique(mut hits)
	mut targets := Relations[vfs.FileId, hir.SymbolId]{}
	for hit in hits {
		use := hit.use
		targets.record(use.file, use.range.start, hit.symbol)
	}
	return Instances{ReferenceIndex(hits), targets}
}

pub fn (c &Instances) members(file FileId, at int) []SymbolId {
	return c.targets.related(file, at)
}
