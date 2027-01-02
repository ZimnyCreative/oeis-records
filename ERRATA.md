# Errata: Spartan v1.8

**2027-01-02** | Historical release: [Zenodo DOI 10.5281/zenodo.25855905](https://doi.org/10.5281/zenodo.25855905).

The six constructive lower bounds, witness data and mathematical theorem declarations are unchanged. This note clarifies comparison baselines, reproducibility, attribution and verification scope.

## Prior bounds

- [OEIS A398429](https://oeis.org/A398429) listed a(17) ≥ 89 and the inequality a(n+1) ≥ a(n)+1 for n ≥ 2 when checked on 2027-01-02. Hence prior implied lower bounds for n = 18 and n = 19 were at least 90 and 91. The historical N18 comparison to 85 is numerically true but weaker than the implied baseline of 90.
- [OEIS A400437](https://oeis.org/A400437) listed a(39) ≥ 26 and a(40) ≥ 27 on that date. The historical N39 source comment described a world record; the evidence supports an improvement over the OEIS-listed lower bound, not a worldwide-priority claim. No n = 42 lower bound was listed there.
- None of the six results asserts an exact optimum or an exhaustive determination of which witnesses were published first.

## Verification scope

An independent exact finite check on 2027-01-02 enumerated integer partitions, computed multinomial coefficients with exact integer arithmetic, and checked all unordered pairwise sums (including equal-element pairs). For the torus witnesses, every primitive direction in Z_n × Z_n was tested for line occupancy. All six witnesses satisfy their sequence definitions.

| Sequence | Term | Witness size | Independent check |
|---|---:|---:|---|
| A398429 | 17 | 96 | 4,656 distinct sums; all values in B(17) |
| A398429 | 18 | 119 | 7,140 distinct sums; all values in B(18) |
| A398429 | 19 | 133 | 8,911 distinct sums; all values in B(19) |
| A400437 | 39 | 27 | 1,344 primitive directions; at most 2 points on any line |
| A400437 | 40 | 30 | 1,152 primitive directions; at most 2 points on any line |
| A400437 | 42 | 27 | 1,152 primitive directions; at most 2 points on any line |

The JSON witnesses also match the concrete data in the Lean source files. This finite validation does not independently replay the Lean proofs. The archive includes no independent stock Lean replay or axiom-audit receipt. The Challenge module uses intentional target placeholders; the Results library is the solution. The comparator configuration requires a separately supplied comparator-enabled environment; the archive does not bundle the comparator. See the [README](README.md) for pinned-toolchain reproduction and axiom-audit instructions.

## Historical archive and attribution

The original v1.8 ZIP is a historical artifact. Its SHA-256 is `fb3884d4c86f5d08ecb0a956d315b1c4ec173f813c03a1bf70a09e5dcdc8dfee`. This erratum and related documentation changes clarify the original archive without altering its mathematical content.

The artifacts were developed through AI-assisted research at Zimny Creative. Prior definitions and results: [Felix Huber, *Large Sidon Subsets of Distinct Multinomial Coefficients* (2026)](https://arxiv.org/abs/2608.02667), [OEIS A398429](https://oeis.org/A398429), and Azmi C. Özgen, [OEIS A400437](https://oeis.org/A400437), its [witnesses and checker](https://oeis.org/A400437/a400437.txt), and the earlier literature cited there.
