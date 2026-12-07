.PHONY: verify pdfs archives
PYTHON ?= python3

verify:
	$(PYTHON) check.py
	mkdir -p build/lean
	lean -o build/lean/TransportColour.olean TransportColour.lean
	LEAN_PATH=build/lean lean RecorderComplexity.lean

pdfs:
	$(PYTHON) build.py pdfs

archives:
	$(PYTHON) build.py archives
