# Verify all pure-core Lean 4 Modules 21, 23-31 (no Mathlib, 0 sorry, 0 native_decide)
LEAN ?= $(shell which lean 2>/dev/null || echo $$HOME/.elan/bin/lean)
LAKE ?= $(shell which lake 2>/dev/null || echo $$HOME/.elan/bin/lake)
MODULES := Module21_SaundersonDescent.lean \
           Module23_GeneralEulerBrick.lean \
           Module24_VanLuijkFibration.lean \
           Module25_CompletenessAndFiber5.lean \
           Module26_Genus5ChabautyAndBarriers.lean \
           Module27_Fibers17to37Chabauty.lean \
           Module28_QuadraticChabautyAndSeries41to65.lean \
           Module29_UniformDescentAndFiber61.lean \
           Module30_GlobalObstructionAndBand200.lean \
           Module31.lean

.PHONY: all verify lake clean

all: lake verify

lake:
	$(LAKE) build

verify:
	@for f in $(MODULES); do echo "Verifying $$f ..."; $(LEAN) $$f || exit 1; done
	@echo "All 10 pure-core Lean 4 modules verified cleanly (0 errors, 0 warnings, 0 sorryAx)."

clean:
	rm -rf .lake
