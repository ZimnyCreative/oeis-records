# Zimny Creative — Verified OEIS Lower Bounds

Lean `4.37.1` (`leanprover/lean4:v4.37.1`) proofs and explicit coordinate witnesses for six constructive lower bounds (`0` external dependencies):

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
- `Results.lean`, `Results/All.lean`, `Results/OEIS_*.lean` — Complete Lean `4.37.1` proofs
- `comparator.json` — Configuration for `lake comparator`
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` — Pinned Lean `4.37.1` build configuration
- `witnesses/oeis_a398429_witnesses.json`, `witnesses/oeis_a400437_witnesses.json` — Explicit integer/coordinate witnesses
- `LICENSE`, `NOTICE` — Apache License 2.0 (Copyright 2026 Zimny Creative)

## Verify

```bash
lake build
lake comparator
```
