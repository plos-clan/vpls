module main

import os

fn test_parser_type_contracts() {
	directory := @VMODROOT + '/build/parser_types_${os.getpid()}'
	if os.exists(directory) {
		os.rmdir_all(directory)!
	}
	os.mkdir_all(directory)!
	defer { os.rmdir_all(directory) or {} }
	source := @VMODROOT + '/modules/parser'
	os.cp(source + '/v.mod', directory + '/v.mod')!
	for path in os.walk_ext(source, '.v') {
		if path.ends_with('_test.v') {
			continue
		}
		target := directory + path[source.len..]
		os.mkdir_all(os.dir(target))!
		os.cp(path, target)!
	}
	mut sources := map[string]string{}
	sources['valid'] = 'next := p.then(Expression{}, p.builder.start(),' +
		' contract_receiver)\np.drive(next)'
	sources['checkpoint'] = 'p.progress(p.builder.start())'
	sources['marker'] = 'p.builder.complete(p.cursor, .name)'
	sources['completed'] = 'p.builder.precede(p.builder.start())'
	sources['construct'] = '_ := Completed{}'
	sources['uninitialized'] = '_ := Marker{}'
	sources['cursor'] = '_ := TokenCursor{}'
	sources['state'] = 'p.then(Expression{}, false,' +
		' contract_receiver)'
	mut expected := map[string]string{}
	expected['checkpoint'] = 'int'
	expected['marker'] = 'syntax.Marker'
	expected['completed'] = 'syntax.Completed'
	expected['construct'] = 'must be initialized'
	expected['uninitialized'] = 'must be initialized'
	expected['cursor'] = 'must be initialized'
	expected['state'] = 'as `fn ('
	header := 'module parser\nimport modules.lexer { Lexed }\n' +
		'import modules.syntax { Completed, Marker }\n' +
		'fn contract_receiver(mut p Parser, state Marker) Dispatch {\n' +
		'return p.complete(state, .group_expression) }\n' +
		'fn test_contract() {\n' +
		'mut p := Parser{entry: .file}\n' +
		"p.reset(Lexed.new('x'), .record)\n"
	probe := directory + '/contract_test.v'
	output := directory + '/contract'
	mut command := [@VEXE, '-gc', 'none', '-nocache']
	command << ['-o', output, probe]
	for name, body in sources {
		os.write_file(probe, header + body + '\n}\n')!
		result := os.exec(command)
		if name == 'valid' {
			assert result.exit_code == 0, result.output
			continue
		}
		assert result.exit_code != 0, name
		lines := result.output.split_into_lines()
		errors := lines.filter(it.contains(': error:'))
		messages := errors.map(it.all_after(': error:')).join('\n')
		assert messages.contains(expected[name]), result.output
	}
}
