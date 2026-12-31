module hir

import modules.lexer
import modules.syntax { Element, Walk }

pub type Infix = string

fn Infix.from(op lexer.Kind) ?Infix {
	name := match op {
		.kw_in { 'in' }
		.equal, .not_equal { '==' }
		.less, .less_equal, .greater, .greater_equal { '<' }
		.plus, .plus_assign { '+' }
		.minus, .minus_assign { '-' }
		.star, .star_assign { '*' }
		.slash, .slash_assign { '/' }
		.percent, .percent_assign { '%' }
		.power, .power_assign { '**' }
		else { return none }
	}
	return Infix(name)
}

struct Calculation {
	Formula
	site Span
}

type ImplicitCall = NameSite[string]

fn ImplicitCall.assignment(op Element) ?ImplicitCall {
	name := if op.token == .kw_in { 'next' } else { Infix.from(op.token)? }
	return ImplicitCall{name, Span.trimmed(op)}
}

fn (call ImplicitCall) apply(receiver ValueOrigin, scope ScopeId,
	mut body BodyLowering) ValueOrigin {
	use := body.member(.implicit_call, source: receiver)
	facts := body.names.intern(call.id)
	id := ReferenceId{body.references.len}
	body.references << Reference{use, facts, scope}
	body.reference_spans << NameSite[ReferenceId]{id, call.selection}
	if call.id == 'next' { return ValueOrigin{ root: id } }
	return receiver
}

fn (mut l BodyLowering) index_site(input Operand, parts Walk) {
	if l.mode == .diagnostics { return }
	mut children := parts
	open := children.token() or { return }
	if open.token != .left_bracket { return }
	span := Span.trimmed(open)
	if input.role != .write {
		l.value_steps << ImplicitCall{'[]', span}
		return
	}
	if !input.compound {
		l.value_steps << ImplicitCall{'[]=', span}
		return
	}
	close := children.token() or { return }
	if close.token != .right_bracket { return }
	l.value_steps << ImplicitCall{'[]=', Span.trimmed(close)}
	l.value_steps << ImplicitCall{'[]', span}
}
