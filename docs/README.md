# Constructive lower bounds for two OEIS sequences

Zimny Creative's Spartan v1.8 release contains six explicit finite combinatorial witnesses and Lean 4.37.1 proof sources with no external Lean package dependencies. The bounds are not claims of optimality or worldwide priority.

## Results

| Sequence | Term | Constructive lower bound | Lean proof module |
|---|---:|---:|---|
| [A398429](https://oeis.org/A398429), multinomial Sidon sets | 17 | 96 | [N17/N18](../Results/OEIS_A398429_MultinomialSidon_N17_N18.lean) |
| A398429 | 18 | 119 | [N17/N18](../Results/OEIS_A398429_MultinomialSidon_N17_N18.lean) |
| A398429 | 19 | 133 | [N19](../Results/OEIS_A398429_MultinomialSidon_N19.lean) |
| [A400437](https://oeis.org/A400437), discrete torus no-three-in-line | 39 | 27 | [N39](../Results/OEIS_A400437_N39_LowerBound27.lean) |
| A400437 | 40 | 30 | [N40](../Results/OEIS_A400437_TorusNoThreeInLine_N40.lean) |
| A400437 | 42 | 27 | [N42](../Results/OEIS_A400437_TorusNoThreeInLine_N42.lean) |

The multinomial witnesses consist of distinct integer multinomial coefficients with distinct unordered pairwise sums (including equal-element pairs). The torus witnesses are sets of distinct points in `Z_n × Z_n` without three distinct points on a primitive torus line. The exact formal definitions and six target statements are in [Challenge.lean](../Challenge.lean); the solution proof sources are in [Results/All.lean](../Results/All.lean) and its imported modules.

## Reproduce

With Git and an installed Lean toolchain manager (`elan`):

```bash
git clone https://github.com/ZimnyCreative/oeis-records.git
cd oeis-records
lean --version
lake build
```

Check that the Lean version matches [lean-toolchain](../lean-toolchain) (`leanprover/lean4:v4.37.1`). The [Lake configuration](../lakefile.toml) builds the `Results` library; the [manifest](../lake-manifest.json) declares no external packages.

The repository provides [comparator.json](../comparator.json), listing all six theorem names and permitted axioms for an external comparator-enabled environment. The comparator executable is not bundled. The separate challenge target file deliberately uses placeholder proofs; the Results library is the solution to check. The [main README](../README.md) gives the stock Lean build and axiom-audit instructions. An independent stock Lean replay or axiom-audit receipt is not included. See [ERRATA.md](../ERRATA.md) for the scope of an independent exact witness check and archive clarifications.

## Witness files and citation

- [A398429 integer witnesses](../witnesses/oeis_a398429_witnesses.json)
- [A400437 coordinate witnesses](../witnesses/oeis_a400437_witnesses.json)
- [Apache 2.0 license](../LICENSE) and [notice](../NOTICE)

Cite the [repository](https://github.com/ZimnyCreative/oeis-records), the exact commit used and the relevant OEIS sequence.

## Attribution

These artifacts were developed through AI-assisted research at Zimny Creative.
Prior definitions and results: [Felix Huber, *Large Sidon Subsets of Distinct Multinomial Coefficients* (2026)](https://arxiv.org/abs/2608.02667) and [OEIS A398429](https://oeis.org/A398429); Azmi C. Özgen, [OEIS A400437](https://oeis.org/A400437), its [witnesses and checker](https://oeis.org/A400437/a400437.txt), and the earlier literature cited there.
