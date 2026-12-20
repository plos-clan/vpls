module formatting

import modules.vfs { Path }
import modules.hir { Span }
import modules.lexer { Scanner }
import modules.task { Control }
import modules.text { Replacement, Snapshot }

pub struct Document {
pub:
	uri     string @[required]
	content string @[required]
}

pub fn Document.path(uri string) ?string {
	local := Path.from_uri(uri) or { return 'source.v' }
	return if local.contains('_vfmt_off') { none } else { string(local) }
}

pub interface DocumentFormatter {
	format(document Document, control Control) !string
}

@[noinit]
pub struct Selection {
	source &Snapshot
mut:
	regions []Span
}

pub fn Selection.within(source &Snapshot, mut spans []Span) Selection {
	for i in 1 .. spans.len {
		if spans[i - 1].start <= spans[i].start { continue }
		spans.sort(a.start < b.start)
		break
	}
	mut count := 0
	for span in spans {
		if span.start == span.end { continue }
		if count == 0 || spans[count - 1].end < span.start {
			spans[count] = span
			count++
			continue
		}
		prev := spans[count - 1]
		spans[count - 1] = Span{prev.start, int_max(prev.end, span.end)}
	}
	spans.trim(count)
	return Selection{source, spans}
}

fn (mut s Selection) intersection(area Span) ?Span {
	eof := s.source.content.len
	for s.regions.len > 0 {
		end := s.regions[0].end
		if area.start < end || end == eof { break }
		s.regions.drop(1)
	}
	region := s.regions[0] or { return none }
	if area.end < region.start { return none }
	start := int_max(area.start, region.start)
	return Span{start, int_min(area.end, region.end)}
}

pub fn (s Selection) format(uri string, driver DocumentFormatter,
	control Control) ![]Replacement {
	if s.regions.len == 0 { return [] }
	input := Document{uri, s.source.content}
	output := driver.format(input, control)!
	control.poll(0)!
	change := text.FormattedEdit.between(s.source, output)!
	edit := change.Replacement
	if edit.start == edit.end && edit.text.len == 0 { return [] }
	mut pending := s
	area := Span{edit.start, edit.end}
	overlap := pending.intersection(area) or { return [] }
	if overlap == area { return [edit] }
	before := Scanner{ source: s.source.content }
	after := Scanner{ source: output }
	mut plan := Projection{
		selection: pending
		endings:   change.endings
		before:    TokenStream{ Scanner: before, control: control }
		after:     TokenStream{ Scanner: after, control: control }
	}
	plan.align(control)!
	return plan.verify(uri, driver)
}
