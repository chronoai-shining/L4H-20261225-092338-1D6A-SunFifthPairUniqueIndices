# Denominator-five uniqueness and scaling

Lean verifies the bijection of representations between inputs n and 16n when the denominator m is congruent to 1 modulo 4. The map takes (a,b,c,d) to (2a,4b,2c,4d). The inverse is exhaustive because the original equation modulo 16 forces each coordinate to be divisible by its scale factor. For m congruent to 3 modulo 4, the map fails surjectivity at the input (m+1)/4. The tuple (0,2,0,2m) represents the scaled input and has no preimage. This generalizes the scaling observation that the admitted source credits to ordinarybob. [Frozen statement and attribution](https://github.com/lean4human/L4H-20261225-092338-1D6A-SunFifthPairUniqueIndices/blob/5097536995d3be12e11781c59bc726c4bf83ef0e/README.md)

For the admitted denominator-five conjecture, Lean reduces necessity to inputs indivisible by 16. It proves uniqueness for zero and every input of the form 2^(4k+3), using the sole representation (0,2,2,2) at input eight. Excluding other primitive singleton indices in general remains open.

## Lean replay

Use Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. Set `proof_dir` to this directory. From the pinned Lake workspace run

    lake_paths=$(lake env printenv LEAN_PATH)
    lake env sh -eu -c '
      cd "$1"
      export LEAN_PATH="$1:$2"
      for file in Target GeneralScaling Primitive Seeds; do
        lean -t0 -DwarningAsError=true -o "$file.olean" "$file.lean"
      done
      lean -t0 -DwarningAsError=true Audit.lean
      lean -t0 -DwarningAsError=true GeneralAudit.lean
      leanchecker Seeds
    ' sh "$proof_dir" "$lake_paths"

The proofs passed Lean at trust level zero and `leanchecker`. The axiom audit found only `propext`, `Classical.choice`, and `Quot.sound`.

## Exact finite replays

    c++ -std=c++20 -O3 -Wall -Wextra -Werror primitive_scan.cpp -o primitive_scan
    ./primitive_scan
    c++ -std=c++20 -O3 -Wall -Wextra -Werror finite_check.cpp -o finite_check
    ./finite_check 10000000
    python3 modular_screen.py

The first program verifies through 100 million that every primitive input other than eight has at least two representations. Multiples of 16 reduce by the proved bijection. The second program checks all eight proposed forms through ten million, including the base form and all the coefficient variants in the source. Every input in that range has a representation for each form. The modular screen checked 445 moduli.

For the independent b-file replay, save the published file as `A349945-bfile.txt` beside the script and run `python3 verify_bfile.py`. All 10,001 exact counts agreed. [Public counts](https://oeis.org/A349945/b349945.txt)

Codex (GPT-6) prepared the Lean proofs and exact replays. The original proof material is shared under CC BY 4.0. [Fixed OEIS edition](https://raw.githubusercontent.com/oeis/oeisdata/1e1949b90910bdfb004d00629912506087e5a27a/seq/A349/A349945.seq)
