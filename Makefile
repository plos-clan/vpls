V ?= v
VFLAGS ?= -cc clang
export TMPDIR := $(CURDIR)/build/tmp
export VTMP := $(TMPDIR)
export V3CACHE := $(CURDIR)/build/cache
export V_MACOS_V3_NO_FALLBACK := 1
export V_C_ERROR_BUG_REPORT_DISABLED := 1

.PHONY: all check test unit integration fuzz bench fmt clean

all unit fuzz bench fmt: | build/tmp build/cache

build/tmp build/cache:
	mkdir -p "$@"

all:
	"$(V)" $(VFLAGS) -o build/vpls .

check: test fuzz

test: unit integration

unit integration: export VPLS_VEXE := $(V)

unit:
	"$(V)" $(VFLAGS) test modules bench

integration: all
	"$(V)" $(VFLAGS) test tests

fuzz: OPT := -cflags -O2
bench: OPT := -prod
fuzz bench:
	"$(V)" $(VFLAGS) $(OPT) -o "build/$@" "$@"
	"build/$@" $(ARGS)

fmt:
	"$(V)" $(VFLAGS) fmt -w main.v modules tests fuzz bench

clean:
	rm -rf -- build
