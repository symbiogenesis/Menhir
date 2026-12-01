ROCQ              ?= "$(COQBIN)rocq"
MENHIR            := dune exec menhir --
MENHIRFLAGS       := --rocq --rocq-no-version-check

Makefile.coq: _CoqProject Makefile
	@ $(ROCQ) makefile -f _CoqProject -o Makefile.coq

Parser.v Nullable.v: %.v: %.vy
	@ $(MENHIR) $(MENHIRFLAGS) $<

ifneq ($(MAKECMDGOALS),clean)
-include Makefile.coq
endif

.PHONY: test clean
test: Tests.vo

clean::
	@ git clean -fdX
