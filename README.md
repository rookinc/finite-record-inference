# What Must an Instrument Remember?

**Exact Historical Inference from a Finite Record**  
Scott Allen Cave · Matsqui Territory — Abbotsford, British Columbia, Canada

A clock stops and a reader learns its final position and a label about where it began. How much memory must the clock carry to identify its start at every possible stopping time? The paper gives the exact capacity for finite deterministic motion and studies the cost of designing a recorder.

[Journal PDF](dist/historical-inference.pdf) · [CoRI edition](dist/house-edition.pdf) · [Online Resource 1](dist/ESM_1.zip)

## Reproduce the results

Use Python 3.8 or newer, GNU Make, and Lean 4.16.0. The Lean version is pinned in `lean-toolchain`. Python uses its standard library. All Lean imports come from the pinned Lean distribution and the two local files.

    make verify

The Python enumeration covers 216 cases and finds 43 strict improvements. Lean checks the recorder capacity, the explicit three-state reductions, the circuit-label upper bound and polynomial bounds. The files print their axiom dependencies.

## Build the paper

    make pdfs
    make archives
    (cd dist && sha256sum -c SHA256SUMS)

Generated PDFs and ZIPs go to `build/`. The journal uses `main.tex` and the CoRI edition uses `house.tex`, with shared text and bibliography. The journal class and BibTeX style are bundled with their original notices. Install TeX Live with pdfLaTeX, BibTeX, standard LaTeX packages, latex-extra, recommended fonts and Latin Modern. Overleaf can also compile either source ZIP.

On Termux, Git, GitHub CLI, Python and Make can be installed with `pkg install git gh python make`. With your native Lean 4.16.0 on PATH, the proofs can be checked directly on the phone. A TeX installation is only needed to regenerate PDFs.

The journal manuscript and supplement originate from the rehearsed submission archive in rookinc/thalion at commit bcc45d1e01a171086f23419c10f9ff69b50f9dac. The house edition uses the same text with the CoRI front matter. This repository builds independently of Thalion.
