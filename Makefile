CC = gcc
CPPFLAGS ?=
CFLAGS ?= -O2
LDFLAGS ?=
LDLIBS ?=
PYTHON ?= python3
JAVA ?= java
TLA_JAR ?= tla2tools.jar
COQC ?= coqc
COQCHK ?= coqchk
COQDEP ?= coqdep
PROOF_JOBS ?= 3
PROOF_RECHECK ?=
COMPCERT_ROOT ?=
VST_ROOT ?=
ROUNDS ?= 1000
SEED ?= 20261208
BENCH_RUNS ?= 60
BASELINE ?=

SOURCES := $(wildcard src/*.c)
HEADERS := $(wildcard include/*.h)
WARNINGS := -std=c17 -Wall -Wextra -Wpedantic
INCLUDES := -D_DEFAULT_SOURCE -Iinclude
DEBUG_CHECKS := -DDUALFLOW_BUFFER_CHECKS

.PHONY: all debug test stress fault-test model verify prove prove-full prove-abstract prove-buffer prove-source sanitize bench clean
all: shared_buffer

shared_buffer: $(SOURCES) $(HEADERS) Makefile
	$(CC) $(CPPFLAGS) $(INCLUDES) $(CFLAGS) $(WARNINGS) $(SOURCES) $(LDFLAGS) $(LDLIBS) -o $@

debug: build/debug/shared_buffer

build/debug/shared_buffer: $(SOURCES) $(HEADERS) Makefile
	mkdir -p $(@D)
	$(CC) $(CPPFLAGS) $(INCLUDES) $(DEBUG_CHECKS) -O0 -g3 $(WARNINGS) $(SOURCES) $(LDFLAGS) $(LDLIBS) -o $@

test: shared_buffer
	$(PYTHON) tests/stress.py --rounds 0

stress: shared_buffer
	$(PYTHON) tests/stress.py --skip-boundary --rounds $(ROUNDS) --seed $(SEED)

build/fault/shared_buffer: $(SOURCES) $(HEADERS) tests/fault_hooks.c Makefile
	mkdir -p $(@D)
	$(CC) $(CPPFLAGS) $(INCLUDES) $(DEBUG_CHECKS) -O0 -g $(WARNINGS) $(SOURCES) tests/fault_hooks.c \
	    -Wl,--wrap=fork,--wrap=writev,--wrap=semget,--wrap=semop,--wrap=waitpid,--wrap=nanosleep \
	    $(LDFLAGS) $(LDLIBS) -o $@

fault-test: build/fault/shared_buffer
	$(PYTHON) tests/faults.py $<

model:
	$(PYTHON) verification/scripts/model.py

verify: model
	$(PYTHON) verification/scripts/tlc.py --java "$(JAVA)" --jar "$(TLA_JAR)"

PROOF_CHECK := $(PYTHON) verification/scripts/prove.py --coqc "$(COQC)" --coqchk "$(COQCHK)"
PROOF_SOURCE := --cc "$(CC)" --flags="$(CPPFLAGS) $(INCLUDES) $(CFLAGS) $(WARNINGS)" \
    --ldflags="$(LDFLAGS)" --ldlibs="$(LDLIBS)"
ifneq ($(strip $(COMPCERT_ROOT)),)
PROOF_SOURCE += --compcert "$(COMPCERT_ROOT)"
endif
ifneq ($(strip $(VST_ROOT)),)
PROOF_SOURCE += --vst "$(VST_ROOT)"
endif

prove:
	@$(PROOF_CHECK) --scope protocol

# Whole-program verification still has open failure-safety obligations.
prove-full:
	$(PROOF_CHECK) --scope full $(PROOF_SOURCE)

prove-abstract:
	$(PROOF_CHECK) --scope abstract

prove-buffer:
	$(PROOF_CHECK) --scope buffer $(PROOF_SOURCE)

prove-source:
	$(PROOF_CHECK) --scope source $(PROOF_SOURCE)

# Each layer checks only its stated roots and their transitive dependencies.
PROOF_LAYERS := prove-normal prove-rejection prove-linux prove-buffer-linked prove-buffer-interruption prove-buffer-execution prove-stage2
.PHONY: $(PROOF_LAYERS)
$(PROOF_LAYERS):
	$(PYTHON) -B verification/scripts/prove_layer.py --layer $(patsubst prove-%,%,$@) \
	    --coqc "$(COQC)" --coqchk "$(COQCHK)" --coqdep "$(COQDEP)" --jobs "$(PROOF_JOBS)" \
	    $(if $(strip $(PROOF_RECHECK)),--recheck "$(PROOF_RECHECK)") $(PROOF_SOURCE)

build/sanitize/shared_buffer: $(SOURCES) $(HEADERS) Makefile
	mkdir -p $(@D)
	$(CC) $(CPPFLAGS) $(INCLUDES) $(DEBUG_CHECKS) -O1 -g $(WARNINGS) -fsanitize=address,undefined \
	    -fno-omit-frame-pointer $(SOURCES) $(LDFLAGS) $(LDLIBS) -o $@

sanitize: build/sanitize/shared_buffer
	ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1 \
	    $(PYTHON) tests/stress.py --binary $< --rounds 30 --seed $(SEED)

bench: shared_buffer
	$(PYTHON) tests/bench.py --runs $(BENCH_RUNS) $(if $(BASELINE),--baseline "$(BASELINE)")

clean:
	rm -f shared_buffer
	rm -rf build
