module main

import os
import modules.server { Server, Session }
import modules.rpc { Codec }
import modules.host { Toolchain }
import modules.stdio
import modules.transport { Stream }
import modules.vfs { Store }

fn main() {
	os.signal_ignore(.pipe)
	tools := Toolchain.system() or {
		eprintln(err)
		exit(1)
	}
	mut input := stdio.Input.open(os.stdin().fd) or {
		eprintln(err)
		exit(1)
	}
	stream := Stream.new(input, stdio.Output{})
	session := Session.new(&Store{}, tools.workspace, tools.formatter)
	mut app := Server.new(stream, Codec{}, session)
	code := app.run() or {
		eprintln(err)
		1
	}
	input.close() or {
		eprintln(err)
		exit(1)
	}
	exit(code)
}
