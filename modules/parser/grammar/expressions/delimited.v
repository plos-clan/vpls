module parser

import modules.syntax { Kind, Marker }
import modules.lexer

fn (mut p Parser) delimiter_end(node Node) Dispatch {
	closing := match node.kind {
		.interpolation { lexer.Kind.interpolation_end }
		else { .right_paren }
	}
	p.expect(closing)
	return node.resume(mut p)
}

fn (mut p Parser) interpolation_end(marker Marker) Dispatch {
	node := Node{marker, .interpolation}
	if p.current() == .colon {
		p.wait(node, Parser.delimiter_end)
		return p.format_spec()
	}
	return p.delimiter_end(node)
}

fn (mut p Parser) argument() Dispatch {
	if p.named_argument() || p.current() == .colon {
		node := Node{p.builder.start(), .field_initializer}
		return p.field_value(node, Expression{})
	}
	sharing := p.current() == .kw_shared && p.peek() == .identifier
	if !sharing && p.current() !in [.kw_mut, .ellipsis] {
		return Expression{}
	}
	marker := p.builder.start()
	if p.current() != .ellipsis {
		p.bump()
	}
	p.take(.ellipsis)
	return p.wrap(Node{marker, .argument}, Expression{})
}

fn (mut p Parser) index_start(index Node) Dispatch {
	if p.current() == .range {
		return p.index_end(index)
	}
	reference := p.current() in [.ampersand, .logical_and]
	operand := if reference { p.significant_after(p.cursor) } else { p.cursor }
	if p.definite_type(operand) {
		return p.then(TypeMode.normal, index, Parser.index_type)
	}
	return p.then(Expression{}, index, Parser.index_end)
}

fn (mut p Parser) index_type(index Node) Dispatch {
	if p.current() != .left_brace { return p.index_end(index) }
	body := Node{p.builder.start(), .type_expression}
	construction := Invocation[Node]{body, Parser.construction}
	return p.then(construction, index, Parser.index_end)
}

fn (mut p Parser) index_end(index Node) Dispatch {
	if p.take(.comma) {
		return Invocation[Node]{index, Parser.index_start}
	}
	if p.current() != .range {
		p.expect(.right_bracket)
		applied := p.current() in [.left_paren, .left_brace, .dot]
		if !applied { return index.resume(mut p) }
		return p.complete(index.marker, .bracket_application)
	}
	p.bump()
	if p.current() !in [.right_bracket, .comma] {
		return p.then(Expression{}, index, Parser.slice_end)
	}
	return p.slice_end(index)
}

fn (mut p Parser) string_parts(marker Marker) Dispatch {
	if p.current() in [.string_end, .eof] {
		p.expect(.string_end)
		return p.complete(marker, .string_expression)
	}
	if p.current() == .interpolation_start {
		p.wait(marker, Parser.string_parts)
		return p.then(Expression{}, p.open(), Parser.interpolation_end)
	}
	if p.current() != .string_text {
		p.report(.unexpected_token, .string_end)
	}
	p.bump()
	return Invocation[syntax.Marker]{marker, Parser.string_parts}
}

fn (mut p Parser) slice_end(index Node) Dispatch {
	if p.take(.comma) {
		return Invocation[Node]{index, Parser.index_start}
	}
	p.expect(.right_bracket)
	return p.complete(index.marker, .slice_expression)
}
