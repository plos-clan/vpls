module parser

import modules.syntax { Marker, Kind }

fn (mut p Parser) array_item() Dispatch {
	current := p.current()
	if current == .ellipsis {
		marker := p.open()
		return p.wrap(Node{marker, .update_expression}, line_expr)
	}
	if current == .range {
		p.bump()
		return p.advance()
	}
	if current in [.comma, .semicolon, .colon] {
		p.report(.expected_expression, .eof)
		p.bump()
		return p.advance()
	}
	return line_expr
}

fn (mut p Parser) array_suffix(node Node) Dispatch {
	mut typed := p.type_start() && p.current() !in [.bang, .left_paren]
	if p.current() == .left_bracket {
		typed = p.type_operand_at(p.cursor)
	}
	if p.current() in [.ampersand, .logical_and] {
		previous := p.input.token(p.cursor - 1)
		typed = previous.kind == .right_bracket
	}
	if node.kind == .array_literal || p.line_break || !typed {
		return p.complete(node.marker, .array_literal)
	}
	return p.then(TypeMode.literal, node, Parser.typed_value)
}

fn (mut p Parser) type_value(marker Marker) Dispatch {
	kind := match p.type_head(p.cursor) {
		.map_type { Kind.map_expression }
		.channel_type { Kind.channel_expression }
		else { Kind.type_expression }
	}
	node := Node{marker, kind}
	return p.then(TypeMode.normal, node, Parser.typed_value)
}

fn (mut p Parser) typed_value(node Node) Dispatch {
	if p.current() == .left_brace {
		return p.construction(node)
	}
	if node.kind == .array_initializer && p.current() == .left_bracket {
		marker := p.open()
		list := Sequence{ marker: marker, kind: .array_literal }
		return p.wrap(node, list)
	}
	return node.resume(mut p)
}

fn (mut p Parser) braced_expression(marker Marker) Dispatch {
	first := p.peek()
	word := first == .identifier
	query := first == .kw_if || (word && !p.map_literal_start())
	kind := if query { Kind.query_expression } else { Kind.map_expression }
	return p.construction(Node{marker, kind})
}

fn (mut p Parser) construction(node Node) Dispatch {
	p.pending << node
	scope := Scope{ owner: node.kind }
	return ListStart{ kind: .construction_body, scope: scope }
}

fn (mut p Parser) construct_item(owner Kind) Dispatch {
	marker := p.builder.start()
	current := p.current()
	if current == .ellipsis {
		p.bump()
		return p.wrap(Node{marker, .update_expression}, field_expr)
	}
	word := p.named_argument()
	missing := current == .colon && owner == .struct_expression
	if word || missing {
		kind := match owner {
			.map_expression { Kind.map_entry }
			else { Kind.field_initializer }
		}
		return p.field_value(Node{marker, kind}, field_expr)
	}
	if current in [.comma, .colon, .semicolon, .range] {
		p.report(.expected_expression, .eof)
		p.bump()
		return p.complete(marker, .error)
	}
	node := Node{marker, owner}
	return p.then(field_expr, node, Parser.entry_value)
}

fn (mut p Parser) field_value(node Node, value Expression) Dispatch {
	if p.current().is_word() { p.bump() } else { p.expect(.identifier) }
	p.bump()
	return p.wrap(node, value)
}

fn (mut p Parser) entry_value(node Node) Dispatch {
	if p.current() != .colon {
		if node.kind == .map_expression {
			p.expect(.colon)
		}
		return p.complete(node.marker, .field_initializer)
	}
	p.bump()
	return p.wrap(Node{node.marker, .map_entry}, field_expr)
}

fn (mut p Parser) anonymous_value(marker Marker) Dispatch {
	brace := p.peek()
	first := p.significant_after(p.next)
	next := p.significant_after(first)
	first_kind := p.input.kinds[first]
	word := first_kind.is_word()
	typed := word && p.input.kinds[next] !in [.colon, .comma, .right_brace]
	if brace == .left_brace && typed {
		return p.type_value(marker)
	}
	p.bump()
	return p.construction(Node{marker, .struct_expression})
}
