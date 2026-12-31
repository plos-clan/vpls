module ast

import modules.parser { EntryPoint }

fn test_call_cursor_tracks_only_direct_argument_separators() {
	cases := {
		'outer(|)':                   'outer:0'
		'outer(1|, 2)':               'outer:0'
		'outer(1,| 2)':               'outer:1'
		'outer(inner(1,| 2), 3)':     'inner:1'
		'outer(inner(1, 2)|, 3)':     'outer:0'
		'outer([1, 2], /* , */| 3)':  'outer:1'
		'outer("a,b", {"x": 2},| 3)': 'outer:2'
		'outer(a: 1, b:| 2)':         'outer:0'
		'outer(1, a: 2, b:| 3)':      'outer:1'
		'outer(a: 1, |2)':            'outer:1'
		'outer(1, a: 2, b: 3, |4)':   'outer:2'
		'outer(a: 1, b: 2, 3,| 4)':   'outer:2'
		'outer(1\na: 2\nb:| 3)':      'outer:1'
		'api.outer[int](1,| 2)':      'outer:1'
		'callbacks[0](|)':            'callbacks:0'
		'(outer)(|)':                 'outer:0'
		'outer(fn () { inner(|) })':  'inner:0'
		'outer(fn () {}|, 2)':        'outer:0'
		'outer(fn () { | })':         ''
		'outer|()':                   ''
		'outer()|':                   ''
		'outer()[|0]':                ''
		'outer(unknown(|))':          'unknown:0'
		'outer(1,|':                  'outer:1'
	}
	for marked, expected in cases {
		offset := marked.index('|')?
		content := marked.replace('|', '')
		parsed := EntryPoint.expression.source(content)!
		call := Call.at(parsed.tree.root(), offset) or {
			assert expected == '', marked
			continue
		}
		name := call.callee.name()?.text()
		assert '${name}:${call.argument}' == expected, marked
	}
}

fn test_call_cursor_is_iterative_and_keeps_unknown_callees_distinct() {
	content := 'f('.repeat(10000) + '0' + ')'.repeat(10000)
	parsed := EntryPoint.expression.source(content)!
	call := Call.at(parsed.tree.root(), 20000)?
	assert call.callee.name()?.text() == 'f'
	assert call.argument == 0
	assert Call.at(parsed.tree.root(), -1) == none
	assert Call.at(parsed.tree.root(), content.len + 1) == none
	for source in ['make()(', 'fn () {}('] {
		file := EntryPoint.expression.source(source)!
		found := Call.at(file.tree.root(), source.len)?
		assert found.callee.name() == none
	}
}
