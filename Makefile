PYTHON ?= python3
MDTEXPDF ?= mdtexpdf
PAPER_PDF := robin-discrete-opial-peak-switching.pdf

.DELETE_ON_ERROR:
.PHONY: all check force-check figures pdf lean sums verify-sums clean

all: check figures pdf

check: results/certify_c99.txt results/verify_exact_py.txt results/verify_py.txt

force-check:
	@rm -f results/certify_c99.txt results/verify_exact_py.txt results/verify_py.txt
	@$(MAKE) check

results/certify_c99.txt: code/certify_robin_opial.c code/c99_build_check.sh
	@mkdir -p results
	bash code/c99_build_check.sh > $@
	@cp $@ code/c99_parity_record.txt
	@tail -n 4 $@

results/verify_exact_py.txt: code/verify_exact.py
	@mkdir -p results
	$(PYTHON) -B $< > $@
	@tail -n 1 $@

results/verify_py.txt: code/verify.py
	@mkdir -p results
	$(PYTHON) -B $< > $@
	@tail -n 1 $@

figures:
	$(PYTHON) -B code/make_figures.py

pdf: $(PAPER_PDF) intro/intro.pdf

$(PAPER_PDF): paper.md $(wildcard figures/*.png)
	$(MDTEXPDF) convert --read-metadata $< $@

intro/intro.pdf: intro/intro.md $(wildcard figures/*.png)
	cd intro && $(MDTEXPDF) convert --read-metadata intro.md intro.pdf

lean:
	cd lean && lake exe cache get && lake build

sums:
	find README.md CITATION.cff LICENSE LICENSE-paper.md Makefile PROVENANCE.md paper.md $(PAPER_PDF) intro code figures lean/RobinOpial lean/RobinOpial.lean lean/Challenge.lean lean/AxiomsCheck.lean lean/lakefile.lean lean/lean-toolchain lean/lake-manifest.json results -maxdepth 2 -type f ! -name SHA256SUMS ! -name '*.pyc' ! -path '*/.c99_build/*' | LC_ALL=C sort | xargs sha256sum > results/SHA256SUMS

verify-sums:
	sha256sum -c --quiet results/SHA256SUMS

clean:
	rm -f $(PAPER_PDF) intro/intro.pdf
