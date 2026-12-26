PYTHON   := python3 -B -W error
LEAN     := $(shell command -v lean 2>/dev/null || echo "$$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean")
TECTONIC := $(shell command -v tectonic 2>/dev/null || echo "$$HOME/.local/bin/tectonic")
TEX_SRC  := paper/Hertner_2026_Where_The_Walls_Give_Way_Post_Johnson_Geometry.tex

.PHONY: help verify-python verify-lean verify-tex verify-sums verify-all clean

help:
	@echo "Targets:"
	@echo "  make verify-all     Run Python (18/18), Lean 4, zero-warning TeX, and SHA-256 checks"
	@echo "  make verify-python  Run zero-dependency Python 3 verifier (18/18 check groups)"
	@echo "  make verify-lean    Verify both Lean v4.36.0 certificate files (zero custom axioms)"
	@echo "  make verify-tex     Compile monograph in a temp dir and assert 0 warnings/overfull/underfull"
	@echo "  make verify-sums    Verify SHA256SUMS.txt across all release files"
	@echo "  make clean          Remove temporary build caches"

verify-python:
	@echo "=== [1/4] Standalone Python 3 Verification Suite (18/18 check groups) ==="
	$(PYTHON) scripts/verify_paper5_pure_math.py

verify-lean:
	@echo "=== [2/4] Lean v4.36.0 Zero-Axiom Certificate Verification ==="
	$(LEAN) --version
	$(LEAN) lean4/Paper5_ToricBKK_Cert.lean
	$(LEAN) lean4/Paper5_Binary6399_Ore_Cert.lean

verify-tex:
	@echo "=== [3/4] Zero-Warning LaTeX Compilation Gate ==="
	@tmpdir=$$(mktemp -d); \
	trap 'rm -rf "$$tmpdir"' EXIT; \
	cp "$(TEX_SRC)" "$$tmpdir/monograph.tex"; \
	(cd "$$tmpdir" && "$(TECTONIC)" --keep-logs monograph.tex); \
	if grep -nE "Warning|Overfull|Underfull|Error|! " "$$tmpdir/monograph.log"; then \
	  echo "FAIL: TeX diagnostics detected!"; \
	  exit 1; \
	fi; \
	echo "PASS: TeX compiled cleanly (0 errors, 0 warnings, 0 overfull, 0 underfull)."

verify-sums:
	@echo "=== [4/4] SHA-256 Release Manifest Check ==="
	shasum -a 256 -c SHA256SUMS.txt

verify-all: verify-python verify-lean verify-tex verify-sums
	@echo ""
	@echo "================================================================================"
	@echo "ALL VERIFICATION GATES PASSED (PYTHON 18/18 + LEAN 4 + TEX 0-WARN + SHA-256)"
	@echo "================================================================================"

clean:
	find . -type d -name "__pycache__" -prune -exec rm -rf {} +
	find . -type f -name "*.pyc" -delete
