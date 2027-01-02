# Zimny Creative — Constructive OEIS Lower Bounds

Lean `4.37.1` (`leanprover/lean4:v4.37.1`) proof sources and explicit integer and coordinate witnesses for six constructive lower bounds (no external Lean package dependencies). The bounds are not claims of optimality or worldwide priority.

| Sequence | Term | Lower Bound | Proof Module | Witness |
|---|---:|---:|---|---|
| [OEIS A398429](https://oeis.org/A398429) | `n = 17` | `a(17) >= 96` | `Results/OEIS_A398429_MultinomialSidon_N17_N18.lean` | `witnesses/oeis_a398429_witnesses.json` |
| [OEIS A398429](https://oeis.org/A398429) | `n = 18` | `a(18) >= 119` | `Results/OEIS_A398429_MultinomialSidon_N17_N18.lean` | `witnesses/oeis_a398429_witnesses.json` |
| [OEIS A398429](https://oeis.org/A398429) | `n = 19` | `a(19) >= 133` | `Results/OEIS_A398429_MultinomialSidon_N19.lean` | `witnesses/oeis_a398429_witnesses.json` |
| [OEIS A400437](https://oeis.org/A400437) | `n = 39` | `a(39) >= 27` | `Results/OEIS_A400437_N39_LowerBound27.lean` | `witnesses/oeis_a400437_witnesses.json` |
| [OEIS A400437](https://oeis.org/A400437) | `n = 40` | `a(40) >= 30` | `Results/OEIS_A400437_TorusNoThreeInLine_N40.lean` | `witnesses/oeis_a400437_witnesses.json` |
| [OEIS A400437](https://oeis.org/A400437) | `n = 42` | `a(42) >= 27` | `Results/OEIS_A400437_TorusNoThreeInLine_N42.lean` | `witnesses/oeis_a400437_witnesses.json` |

## Repository Files

- `Challenge.lean` — Target theorem statements (`sorry`-stubbed)
- `Results.lean`, `Results/All.lean`, `Results/OEIS_*.lean` — Lean `4.37.1` proof sources
- `comparator.json` — Configuration for an external comparator-enabled environment (comparator not bundled)
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` — Pinned Lean `4.37.1` build configuration
- `witnesses/oeis_a398429_witnesses.json`, `witnesses/oeis_a400437_witnesses.json` — Explicit integer/coordinate witnesses
- `LICENSE`, `NOTICE` — Apache License 2.0 (Copyright 2026 Zimny Creative)

## Reproduce

With Git and an installed Lean toolchain manager (elan), run these commands in the repository:

```bash
lean --version
lake build
```

Check that the Lean version is `4.37.1`. The default build target is `Results`; `Challenge.lean` contains intentional target placeholders and is not the solution.

For an axiom audit, create a temporary file named `AxiomAudit.lean` in the repository with the following contents and run `lake env lean AxiomAudit.lean`:

```lean
import Results.All
#print axioms oeis_a398429_n17_ge_96
#print axioms oeis_a398429_n18_ge_119
#print axioms oeis_a398429_n19_ge_133
#print axioms oeis_a400437_n39_ge_27
#print axioms oeis_a400437_n40_ge_30
#print axioms oeis_a400437_n42_ge_27
```

The optional `comparator.json` lists the six theorem names and permitted axioms for an external comparator-enabled environment. The comparator executable is not bundled; `lake comparator` is not a standalone command supplied by this project. An independent stock Lean replay or axiom-audit receipt is not included in the release.

See [ERRATA.md](ERRATA.md) for the scope of an independent exact witness check, baseline comparisons and historical archive clarifications.

## Attribution

These artifacts were developed through AI-assisted research at Zimny Creative.
Prior definitions and results: [Felix Huber, *Large Sidon Subsets of Distinct Multinomial Coefficients* (2026)](https://arxiv.org/abs/2608.02667) and [OEIS A398429](https://oeis.org/A398429); Azmi C. Özgen, [OEIS A400437](https://oeis.org/A400437), its [witnesses and checker](https://oeis.org/A400437/a400437.txt), and the earlier literature cited there.
