# Exact Cone Filtration of Example 3.2 (Ternary Decics) in Toric Separating Cones (`arXiv:2411.06468`)

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0_(Init--only)-blue)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![unsolved-science PR #4806](https://img.shields.io/badge/unsolved--science-PR_%234806-brightgreen)](https://github.com/Okidoki9903/unsolved-science/pull/4806)
[![Verify Lean 4](https://github.com/sntntHb/toric-example32-separations-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/toric-example32-separations-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25076097.svg)](https://doi.org/10.5281/zenodo.25076097)

Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms) exact determination of every inclusion in **Example 3.2 (Ternary Decics under the non-lexicographic monomial order on $I_{3,5}$)** from C. Goel, S. Hess, and S. Kuhlmann, *Separating Cones defined by Toric Varieties: Some Properties and Open Problems* (`arXiv:2411.06468`, `FORM-20705`).

## Main Results

The separating cone filtration $\Sigma_{3,10} = C_0 \subseteq C_1 \subseteq \dots \subseteq C_{18} = \mathcal{P}_{3,10}$ satisfies

$$
\Sigma_{3,10} = C_0 = C_1 = \dots = C_8 \subsetneq C_9 \subsetneq C_{10} \subsetneq C_{11} \subsetneq C_{12} \subsetneq C_{13} \subsetneq C_{14} \subsetneq C_{15} \subsetneq C_{16} \subsetneq C_{17} \subsetneq C_{18} = \mathcal{P}_{3,10},
$$

giving **exact count 10 strict inclusions** and **9 strictly separating intermediate cones** $C_9, \dots, C_{17}$ (tightening the authors' upper bound of 13):

1. **All Ten Strict Separations (`Example32.all_ten_strict_separations`, `strict_C8_C9` .. `strict_C17_C18`):** Proved over every ordered field $F$ via explicit monomial-square multiples $f_{11}, \dots, f_{20}$ of the Motzkin ternary sextic, Zariski-closed cubic relations + 3-term AM-GM, coordinate-by-coordinate $LDL^T$ / Schur-complement elimination (`ldl_eliminate`), Motzkin SOS-domination vanishing (`motzkin_sos_dom_vanish`), and monomial-order leading-exponent obstruction.
2. **Structural Reduction of $C_8$ (`Example32.C8_decomposition_theorem`):** Proves every $f \in C_8$ decomposes as a weighted sum of squares plus a PSD ternary decic of degree $\le 2$ in $X_2$ (completing $C_8 = \Sigma_{3,10}$ over $\mathbb{R}$ via the minimal-degree rational normal scroll $S(5,4) \subseteq \mathbb{P}^{10}$ or $2 \times 2$ binary matrix SOS, documented in [`REPORT.md`](REPORT.md)).

*Scope note:* Completely disjoint from open PR `#2388` (dual-cone principal-block test) and strictly refines open PR `#2703` (which proved only the coarse jump $C_4 \subsetneq C_9$ and explicitly left all intermediate steps of Example 3.2 open).

## Files

- [`Example32Separations.lean`](Example32Separations.lean) — 3,784-line standalone pure Lean 4 (`Init`-only) formalization (all main theorems audited to `[propext, Classical.choice, Quot.sound]`).
- [`verify_all.py`](verify_all.py) — portable stdlib-only verifier (monomial order, all 10 Motzkin-multiple identities, $4 \times 4$ sign determinant $-16$, scroll minimal-degree counts, and static Lean audit).
- [`REPORT.md`](REPORT.md) — complete proof and verification summary.

## Verification

```bash
lean Example32Separations.lean
python verify_all.py
```

Requires Lean 4 `v4.36.0` and Python 3.10+.
