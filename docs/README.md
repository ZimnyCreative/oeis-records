# Constructive lower bounds for two OEIS sequences

Zimny Creative's Spartan v1.8 release contains six explicit finite combinatorial witnesses and Lean 4.37.1 proofs with no external package dependencies. The statements establish lower bounds, not claims that the bounds are optimal.

## Results

| Sequence | Term | Proved lower bound | Lean proof module |
|---|---:|---:|---|
| [A398429](https://oeis.org/A398429), multinomial Sidon sets | 17 | 96 | [N17/N18](../Results/OEIS_A398429_MultinomialSidon_N17_N18.lean) |
| A398429 | 18 | 119 | [N17/N18](../Results/OEIS_A398429_MultinomialSidon_N17_N18.lean) |
| A398429 | 19 | 133 | [N19](../Results/OEIS_A398429_MultinomialSidon_N19.lean) |
| [A400437](https://oeis.org/A400437), discrete torus no-three-in-line | 39 | 27 | [N39](../Results/OEIS_A400437_N39_LowerBound27.lean) |
| A400437 | 40 | 30 | [N40](../Results/OEIS_A400437_TorusNoThreeInLine_N40.lean) |
| A400437 | 42 | 27 | [N42](../Results/OEIS_A400437_TorusNoThreeInLine_N42.lean) |

The multinomial witnesses consist of distinct integer multinomial coefficients with distinct unordered pairwise sums (including equal-element pairs). The torus witnesses are sets of distinct points in `Z_n × Z_n` without three distinct points on a primitive torus line. The exact formal definitions and six target statements are in [Challenge.lean](../Challenge.lean); the completed theorem proofs are in [Results/All.lean](../Results/All.lean) and its imported modules.

## Reproduce

With Git and an installed Lean toolchain manager (`elan`):

```bash
git clone https://github.com/ZimnyCreative/oeis-records.git
cd oeis-records
lean --version
lake build
```

Check that the Lean version matches [lean-toolchain](../lean-toolchain) (`leanprover/lean4:v4.37.1`). The [Lake configuration](../lakefile.toml) builds the `Results` library; the [manifest](../lake-manifest.json) declares no external packages.

The repository also provides [comparator.json](../comparator.json) for theorem-to-challenge comparison, listing all six theorem names and permitted axioms. The [main README](../README.md) specifies `lake comparator` for the comparator-enabled verification environment. The separate challenge target file deliberately uses placeholder proofs; the completed result library, not the challenge stubs, is the solution to verify.

## Witness files and citation

- [A398429 integer witnesses](../witnesses/oeis_a398429_witnesses.json)
- [A400437 coordinate witnesses](../witnesses/oeis_a400437_witnesses.json)
- [Apache 2.0 license](../LICENSE) and [notice](../NOTICE)

Cite the [repository](https://github.com/ZimnyCreative/oeis-records), the exact commit used and the relevant OEIS sequence. These artifacts establish the stated constructive lower bounds.
