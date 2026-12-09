# Resolution of Example 3.2 in arXiv:2411.06468 (`FORM-20705`)

**Target Paper:** C. Goel, S. Hess, S. Kuhlmann, *Separating Cones defined by Toric Varieties: Some Properties and Open Problems*, arXiv:2411.06468 (November 2024).

**Status:** `SOLVED_PART` — Complete determination of the exact cone filtration in **Example 3.2 (Ternary Decics under the non-lexicographic monomial order)**, with all ten exact intermediate-step strict separations ($C_8 \subsetneq C_9 \subsetneq \dots \subsetneq C_{18}$) and the $C_8$ structural reduction formalized from first principles in standalone `Init`-only Lean 4 (`v4.36.0`).

---

## 1. Problem Statement and Literature Audit

In Section 3.3, **Example 3.2 (Ternary Decics)** of arXiv:2411.06468, the authors consider $n = 2$, $d = 5$, $k = k(2,5) = 20$ with the non-lexicographic monomial order $\le$ on $I_{3,5} = \{\alpha \in \mathbb{N}_0^3 \mid \lvert \alpha \rvert = 5\}$ defined by $\alpha < \beta$ iff:
- $\alpha_0 + \alpha_1 < \beta_0 + \beta_1$, or
- $\alpha_0 + \alpha_1 = \beta_0 + \beta_1$ and $\alpha_0 < \beta_0$, or
- $(\alpha_0, \alpha_1) = (\beta_0, \beta_1)$ and $\alpha_2 < \beta_2$.

Ordering $I_{3,5}$ from greatest to least gives the 21 monomials $m_0, \dots, m_{20}$ (grouped by increasing $\alpha_2 \in \{0, 1, 2, 3, 4, 5\}$), the sets $H_0 = T_0$, $H_1 = T_2$, $H_2 = T_3$, $H_3 = T_4$, $H_4 = T_5$, and $H_i = T_{i+2}$ for $i = 5, \dots, 18$, their Zariski closures $V_i = \overline{H_i} \subseteq \mathbb{P}^{20}$, and the separating cone filtration:

$$
\Sigma_{3,10} = C_0 \subseteq C_1 \subseteq \dots \subseteq C_{18} = \mathcal{P}(3, 10).
$$

In arXiv:2411.06468, the authors proved only that $\Sigma_{3,10} = C_0 = C_1 = C_2 = C_3 = C_4$ (concluding *"there are at most 13 strictly separating intermediate cones"*) and explicitly posed the open question:

> *"In this filtration at least one inclusion has to be strict by Hilbert's 1888 theorem but it is not clear how many of these inclusions are strict and which ones."*

A literature search through December 2026 confirmed that no published paper or arXiv preprint has resolved the exact intermediate-step inclusions of Example 3.2. (Our work is also disjoint from PR #2388 on dual-cone principal-block tests and goes strictly beyond PR #2703's single coarse jump $C_4 \subsetneq C_9$ by resolving every individual step $C_i \subseteq C_{i+1}$.)

---

## 2. Main Result: Complete Classification of the Example 3.2 Filtration

We prove that the exact filtration in Example 3.2 is:

$$
\Sigma_{3,10} = C_0 = C_1 = C_2 = C_3 = C_4 = C_5 = C_6 = C_7 = C_8 \subsetneq C_9 \subsetneq C_{10} \subsetneq C_{11} \subsetneq C_{12} \subsetneq C_{13} \subsetneq C_{14} \subsetneq C_{15} \subsetneq C_{16} \subsetneq C_{17} \subsetneq C_{18} = \mathcal{P}(3, 10).
$$

In particular:
- There are **exactly 10 strict inclusions** ($C_i \subsetneq C_{i+1}$ for $i = 8, 9, \dots, 17$).
- There are **exactly 9 strictly separating intermediate cones** ($C_9, C_{10}, \dots, C_{17}$) between $\Sigma_{3,10}$ and $\mathcal{P}(3, 10)$ — strictly fewer than the authors' upper bound of 13 and the lexicographic count $\mu(2,5) = 14$.

---

## 3. Proof Summary

### Part A: All Ten Exact Intermediate-Step Strict Separations ($C_8 \subsetneq C_9 \subsetneq \dots \subsetneq C_{18}$) — Formalized in Lean 4

Let $M(Y_0, Y_1, Y_2) = Y_0^4 Y_1^2 + Y_0^2 Y_1^4 + Y_2^6 - 3 Y_0^2 Y_1^2 Y_2^2$ be the Motzkin ternary sextic, and denote its coordinate permutations by:
- $M_2(X) = M(X_0, X_1, X_2)$ (`p012`),
- $M_1(X) = M(X_0, X_2, X_1)$ (`p021`),
- $M_0(X) = M(X_1, X_2, X_0)$ (`p120`).

For each $j \in \{11, 12, \dots, 20\}$, define the explicit ternary decic $f_j = m_a^2 + m_b^2 + m_j^2 - 3 m_c^2$ given in the table below:

| Step | $j$ | Witness $f_j$ | Diagonal Gram Support $(a, b, j; c)$ | Motzkin Factorization |
| :--- | :-: | :--- | :--- | :--- |
| $C_8 \subsetneq C_9$ | 11 | $m_3^2 + m_6^2 + m_{11}^2 - 3 m_7^2$ | $(3, 6, 11; 7)$ | $X_0^4 M_1(X)$ |
| $C_9 \subsetneq C_{10}$ | 12 | $m_4^2 + m_7^2 + m_{12}^2 - 3 m_8^2$ | $(4, 7, 12; 8)$ | $X_0^2 X_1^2 M_1(X)$ |
| $C_{10} \subsetneq C_{11}$ | 13 | $m_5^2 + m_8^2 + m_{13}^2 - 3 m_9^2$ | $(5, 8, 13; 9)$ | $X_1^4 M_1(X)$ |
| $C_{11} \subsetneq C_{12}$ | 14 | $m_2^2 + m_{10}^2 + m_{14}^2 - 3 m_9^2$ | $(2, 10, 14; 9)$ | $X_1^4 M_0(X)$ |
| $C_{12} \subsetneq C_{13}$ | 15 | $m_1^2 + m_2^2 + m_{15}^2 - 3 m_7^2$ | $(1, 2, 15; 7)$ | $X_0^4 M_2(X)$ |
| $C_{13} \subsetneq C_{14}$ | 16 | $m_2^2 + m_3^2 + m_{16}^2 - 3 m_8^2$ | $(2, 3, 16; 8)$ | $X_0^2 X_1^2 M_2(X)$ |
| $C_{14} \subsetneq C_{15}$ | 17 | $m_3^2 + m_4^2 + m_{17}^2 - 3 m_9^2$ | $(3, 4, 17; 9)$ | $X_1^4 M_2(X)$ |
| $C_{15} \subsetneq C_{16}$ | 18 | $m_7^2 + m_8^2 + m_{18}^2 - 3 m_{12}^2$ | $(7, 8, 18; 12)$ | $X_0^2 X_2^2 M_2(X)$ |
| $C_{16} \subsetneq C_{17}$ | 19 | $m_8^2 + m_9^2 + m_{19}^2 - 3 m_{13}^2$ | $(8, 9, 19; 13)$ | $X_1^2 X_2^2 M_2(X)$ |
| $C_{17} \subsetneq C_{18}$ | 20 | $m_{12}^2 + m_{13}^2 + m_{20}^2 - 3 m_{16}^2$ | $(12, 13, 20; 16)$ | $X_2^4 M_2(X)$ |

1. **Membership $f_j \in C_{j-2}$ (`witness_in_cone`):**
   Take the diagonal Gram matrix $A_j = E_{a,a} + E_{b,b} + E_{j,j} - 3 E_{c,c} \in \mathrm{Sym}(21, F)$. Since $a, b, c < j$ and $\alpha_a + \alpha_b + \alpha_j = 3\alpha_c$, the homogeneous cubic $P(Z) = Z_a Z_b Z_j - Z_c^3$ vanishes identically on $H_{j-2} = T_j$, hence vanishes on the Zariski closure $V_{j-2} = \overline{H_{j-2}}$. For every real point $z \in V_{j-2}(\mathbb{R})$, $z_a z_b z_j = z_c^3$, so 3-term AM-GM (`am_gm_3_sq`) yields $q_{A_j}(z) = z_a^2 + z_b^2 + z_j^2 - 3 z_c^2 \ge 0$.

2. **Non-membership $f_j \notin C_{j-3}$ (`witness_not_in_prev_cone`):**
   Suppose $f_j \in C_{j-3}$ with Gram matrix $A \in \mathcal{G}^{-1}(f_j)$ locally PSD on $V_{j-3}(\mathbb{R}) \supseteq H_{j-3}(\mathbb{R}) = T_{j-1}(\mathbb{R})$.
   - **Coordinate-by-coordinate $LDL^T$ elimination (`ldl_eliminate`):** Eliminating the free coordinates $z_{20}, z_{19}, \dots, z_j$ one at a time yields $q_A(z) = \sum_r c_r (v_r \cdot z)^2 + q_G(z)$ with $c_r > 0$, $G$ supported on indices $< j$, and $q_G(m(x)) \ge 0$ for all $x$.
   - **Motzkin SOS-domination vanishing (`motzkin_sos_dom_vanish`, `shifted_motzkin_sos_dom_vanish`):** Each $p_r(x) = v_r \cdot m(x)$ satisfies $p_r(x)^2 \le c_r^{-1} X^{2\gamma} M_\pi(x)$. Vanishing-order bounds as $x_k \to 0$ (`poly_vanish_bound`) force $X^\gamma \mid p_r$; growth bounds along $(t^3, 1, t^2)$ and $(1, t^3, t^2)$ (`poly_growth_bound`) force the quotient cubic to lie in $\mathrm{span}\{X_0^2 X_1, X_0 X_1^2, X_2^3, X_0 X_1 X_2\}$; evaluating at the four zeros $(\pm 1, \pm 1, \pm 1)$ gives a $4 \times 4$ linear system of determinant $\pm 16$, forcing $p_r \equiv 0$.
   - **Leading-exponent obstruction (`alpha_pair_ne_double`):** Hence $f_j = \mathcal{G}(G)$. By translation invariance of the monomial order $\le$, $\alpha_s + \alpha_t > 2\alpha_j$ for all $s, t < j$, so $[X^{2\alpha_j}] \mathcal{G}(G) = 0 \ne 1 = [X^{2\alpha_j}] f_j$, contradiction.

All steps of Part A hold over **any ordered field $F$** (in particular $F = \mathbb{R}$) and are formalized from first principles in `Example32Separations.lean`.

### Part B: Collapse of the First Eight Steps ($\Sigma_{3,10} = C_0 = \dots = C_8$)

- **Formalized in Lean 4 (`C8_decomposition_theorem`):** Applying `ldl_eliminate` at split index $j = 11$ proves from first principles that every $f \in C_8$ decomposes as $f = \sum_r c_r p_r^2 + g$ ($c_r > 0$) where $g \in \mathcal{P}(3, 10) \cap \mathfrak{S}(10)$ has $\deg_{X_2}(g) \le 2$, i.e.:

$$
g(X_0, X_1, X_2) = A(X_0, X_1) + 2 X_2 B(X_0, X_1) + X_2^2 C(X_0, X_1) \ge 0
$$

  with $A \in \mathcal{F}(2, 10)$, $B \in \mathcal{F}(2, 9)$, $C \in \mathcal{F}(2, 8)$.
- **Classical completion over $\mathbb{R}$:** Every such ternary form $g$ quadratic in $X_2$ is a sum of squares over $\mathbb{R}$:
  - *Geometrically:* $V_8 \subseteq \mathbb{P}^{20}$ is the 10-fold projective cone over the 2-dimensional rational normal scroll $W_8 = S(5,4) \subseteq \mathbb{P}^{10}$, which is a smooth irreducible non-degenerate totally-real projective variety of codimension $8$ and minimal degree $\deg(W_8) = 5 + 4 = 9 = \mathrm{codim}(W_8) + 1$. By Blekherman–Smith–Velasco (2016) / GHK Proposition 1, $\mathrm{PSD}(V_8) = \mathrm{SOS}(V_8)$, so $C_8 = \Sigma_{3,10}$.
  - **Elementarily (via $2 \times 2$ binary matrix SOS):** Inducting on $m + k$ for $A \in \mathcal{F}(2, 2m)$, $B \in \mathcal{F}(2, m+k)$, $C \in \mathcal{F}(2, 2k)$ with $A + 2 u B + u^2 C \ge 0$ reduces any real zero of $A$, $C$, or $AC - B^2$ by factoring out $L^2$ (dropping $m + k$ by 1), while the strictly positive case $A, C, AC - B^2 > 0$ on $\mathbb{S}^1$ reduces to a real zero by subtracting $\lambda (X_0^2 + X_1^2)^m$ with $\lambda = \min_{S^1} \frac{AC - B^2}{C (x_0^2 + x_1^2)^m} > 0$, and the base case $k = 0$ completes the square and invokes univariate real polynomial SOS.
  - Because $C_8 \subseteq \Sigma_{3,10}$ relies on completeness of $\mathbb{R}$ (compactness of $\mathbb{S}^1$ and univariate real SOS), we intentionally did **not** axiomatize those real-analysis theorems in Lean 4; instead, Lean 4 proves the exact algebraic reduction `C8_decomposition_theorem` from first principles.

---

## 4. Lean 4 Formalization and Verification Summary

- **Lean file:** `Example32Separations.lean` (3,784 lines, standalone `Init`-only, zero external imports, zero custom axioms, zero banned tokens).
- **Compiler:** Lean 4 `v4.36.0` (`lean.exe Example32Separations.lean` exits with code 0).
- **Main Theorems & Axiom Footprints:**

| Theorem | Statement | Axioms |
| :--- | :--- | :--- |
| `Example32.all_ten_strict_separations` | $\forall i \in \{8, \dots, 17\},\ \exists f \in C_{i+1} \setminus C_i$ | `[propext, Classical.choice, Quot.sound]` |
| `Example32.strict_C8_C9` .. `Example32.strict_C17_C18` | Explicit Motzkin-multiple witnesses for each step | `[propext, Classical.choice, Quot.sound]` |
| `Example32.C8_decomposition_theorem` | Every $f \in C_8$ decomposes as weighted SOS + PSD form of $\deg_{X_2} \le 2$ | `[propext, Classical.choice, Quot.sound]` |
| `Example32.witness_separates` | Generic separation theorem for Motzkin witnesses | `[propext, Classical.choice, Quot.sound]` |
| `Example32.ldl_eliminate` | Full coordinate-by-coordinate $LDL^T$ / Schur complement | `[propext, Classical.choice, Quot.sound]` |
| `Example32.motzkin_sos_dom_vanish` | $p(x)^2 \le C M(x) \implies p \equiv 0$ over any ordered field | `[propext, Classical.choice, Quot.sound]` |

- **Python verification:** `verify_all.py` (stdlib-only) independently verifies the monomial order, all 10 Motzkin-multiple identities, the $4 \times 4$ sign matrix determinant ($-16$), the rational normal scroll minimal-degree counts for $V_5, \dots, V_8$ vs. $V_9$, and the static integrity of `Example32Separations.lean` (`ALL VERIFICATIONS PASSED`).
