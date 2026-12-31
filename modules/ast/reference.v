module ast

import arrays
import modules.lexer { Identifier, Scanner }
import modules.sequence { partition_point, sort_unique }
import modules.task { Control }

pub type ReferenceName = string

const comparisons = ['contains', 'index', 'last_index']
const orderings = ['sort', 'sorted']

pub fn (name ReferenceName) comparison(arity int) ?string {
	if arity == 0 && name in orderings { return '<' }
	if arity == 1 && name in comparisons { return '==' }
	return none
}

const reference_tokens = {
	'next': ['next', 'in']
	'==':   arrays.concat(comparisons, '==', '!=', 'in')
	'<':    arrays.concat(orderings, '<', '>')
}

pub fn (name ReferenceName) find(text string, start int) ?int {
	if name in ['[]', '[]='] { return text.index_after('[', start) }
	tokens := reference_tokens[name] or {
		return Identifier.find(text, name, start)
	}
	mut stop := text.len
	for key in tokens {
		prefix := text.substr_unsafe(0, stop)
		stop = Identifier.find(prefix, key, start) or { continue }
	}
	return if stop == text.len { none } else { stop }
}

pub type NameIndex = []int

pub fn NameIndex.read(text string, control Control) !NameIndex {
	mut names := NameIndex{}
	mut scan := Scanner{ source: text }
	for i := 0; ; i++ {
		control.poll(i)!
		token := scan.next() or { break }
		if !token.kind.is_word() { continue }
		word := text.substr_unsafe(token.start, token.end)
		names << Identifier.unescape(word).hash()
	}
	sort_unique(mut names)
	return names
}

pub fn (keys NameIndex) includes(name ?ReferenceName) bool {
	word := name or { return true }
	if !word.is_identifier() || word in reference_tokens { return true }
	key := word.hash()
	before := fn (a int, b int) bool { return a < b }
	at := partition_point(keys, key, before)
	return at < keys.len && keys[at] == key
}
