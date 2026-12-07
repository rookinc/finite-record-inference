# What Must an Instrument Remember?

**Exact Historical Inference from a Finite Record**  
Scott Allen Cave · Matsqui Territory — Abbotsford, British Columbia, Canada

A clock stops and a reader learns its final position and a label about where it began. How much memory must the clock carry to identify its start at every possible stopping time? The paper gives the exact capacity for finite deterministic motion and studies the cost of designing a recorder.

[Journal PDF](dist/historical-inference.pdf) · [Editable manuscript](dist/manuscript-source.zip) · [Online Resource 1](dist/ESM_1.zip)

## Reproduce the results

Use Python 3.8 or newer, GNU Make, and Lean 4.16.0. The Lean version is pinned in `lean-toolchain`. Python uses its standard library. All Lean imports come from the pinned Lean distribution and the two local files.

    make verify

The Python enumeration covers 216 cases and finds 43 strict improvements. Lean checks the recorder capacity, the explicit three-state reductions, the circuit-label upper bound and polynomial bounds. The files print their axiom dependencies.

## Build the paper

    make pdfs
    make archives
    (cd dist && sha256sum -c SHA256SUMS)

The build writes the PDF and archives to `build/`. The editable manuscript ZIP includes `main.tex`, the journal class and the BibTeX style. Import that ZIP into Overleaf, or compile locally with TeX Live, pdfLaTeX, BibTeX, latex-extra, recommended fonts and Latin Modern.

On Termux, Git, GitHub CLI, Python and Make can be installed with `pkg install git gh python make`. With your native Lean 4.16.0 on PATH, the proofs can be checked directly on the phone. A TeX installation is only needed to regenerate PDFs.
