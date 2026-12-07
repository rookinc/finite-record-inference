What Must an Instrument Remember? Exact Historical Inference from a Finite Record
Foundations of Science • Online Resource 1
Scott Allen Cave
Matsqui Territory — Abbotsford, British Columbia, Canada
Scott@rook.ca

Online Resource 1. Python enumeration of finite recorder examples and Lean proofs of recorder capacity and design complexity.

Extract all files into one directory. Use Python 3 and Lean 4.16.0.
From that directory in a POSIX shell, run

    python3 check.py
    lean -o TransportColour.olean TransportColour.lean
    LEAN_PATH=. lean RecorderComplexity.lean

The Python program enumerates 27 successor maps and eight simple graphs. The
endpoint reduces the global colour count in 43 of the 216 cases. The first
Lean command builds the module imported by the second. Both print axiom
dependencies. The supplement uses the standard library bundled with Lean.
