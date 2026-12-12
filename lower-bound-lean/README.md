# C51a: Unconditional Lower Bound `C_51a >= 58507881967451358 / 10^17` (Erdős Problem #513)

This directory contains a self-contained Lean 4.36.0 (+ Mathlib v4.36.0) formalization proving `C51a.c51a_erdos_max_term_lower_bound` for [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/51a.html) constant `51a` (the Erdős maximum-term constant, Erdős Problem #513):

- `BddAbove {b : ℝ | ∃ a f, IsTranscendentalEntire a f ∧ b = erdosBeta a f}`
- $C_{51a} \ge \dfrac{58507881967451358}{10^{17}} = 0.58507881967451358 > \dfrac{585078819674513478}{10^{18}},$

verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without `native_decide`, `set_option`, or measure-theory imports.

## Provenance & Comparison Benchmarks

- **Mathematical framework adapted from He & Tang (`[HT2026]`, [arXiv:2602.12217](https://arxiv.org/abs/2602.12217))**: This formalization adapts the two-parameter generalization $f_{K,\varepsilon}$ of the Clunie–Hayman construction and proves He–Tang Theorem 2.8 ($\beta(f_{K,\varepsilon}) \ge 1/M_1$ whenever $|P_{K,\varepsilon}(\theta)| \le M_1$ for all $\theta \in \mathbb{R}$) from first principles in `C51a/ScalingTheorem.lean`.
- **Newly certified contribution**: Using a new exact Pythagorean-rational parameter pair $(K_{\mathrm{rat}}, \varepsilon_{\mathrm{rat}})$ ($K_{\mathrm{rat}} = 35681854422336827/10^{16}$, $\varepsilon_{\mathrm{rat}} = \frac{1-t^2}{1+t^2} + i\frac{2t}{1+t^2}$ with $t = -230095711576306439/10^{17}$), `C51a/MarkovLukacsCert.lean` and `C51a/MainProof.lean` construct an explicit rational polynomial nonnegativity decomposition together with exact rational coefficient-error and tail bounds to certify $C_{51a} \ge 58507881967451358 / 10^{17}$.
- **Meaning of the numerical comparison benchmarks**:
  - **`[R2026b]`** (André Röhrig, *A small parameter improvement for the Erdős maximum-term constant*, 9 September 2026, commit `ed6387399cf6de02eaa4cf10c43787633496619a`, recorded on `teorth/optimizationproblems` constant `51a`): established the lower bound $C_{51a} \ge 0.5850788196744$ using a specific He–Tang parameter pair $(K_{\mathrm{R}}, \varepsilon_{\mathrm{R}})$ with $K_{\mathrm{R}} = 3.5681854310698435$ and $\varepsilon_{\mathrm{R}} = e^{i\alpha_{\mathrm{R}}}$ ($\alpha_{\mathrm{R}} = 3.9615431126097391$).
  - **`[Can2026d]`** (Arhan Canli, *Independent exact replay of the `[R2026b]` certificate*, `teorth/optimizationproblems` PR #184, 2026, commit `ad5a4b17586a8c568ecc10d7fa78082830eefd95`): replayed that specific `[R2026b]` witness function $f_{K_{\mathrm{R}}, \varepsilon_{\mathrm{R}}}$ and certified the two-sided enclosure $\beta(f_{K_{\mathrm{R}}, \varepsilon_{\mathrm{R}}}) \in [0.585078819674513477028433803123,\; 0.585078819674513477028434145442]$. The upper endpoint `0.585078819674513477028434145442` bounds $\beta(f_{K_{\mathrm{R}}, \varepsilon_{\mathrm{R}}})$ for that single witness function (it is not an upper bound on $C_{51a}$ itself).
  - Hence the third conjunct `585078819674513478 / 10^18 < erdosMaxTermConst` confirms that our new witness strictly exceeds both `[R2026b]`'s recorded lower bound on $C_{51a}$ and `[Can2026d]`'s certified upper endpoint for the `[R2026b]` witness function, demonstrating a genuine parameter improvement within the He–Tang family.

## Proof Architecture

1. **`C51a/Defs.lean`**: Proves Cauchy's inequality `‖a n‖ * r^n ≤ maxModulus f r` and `BddAbove {b : ℝ | ∃ a f, IsTranscendentalEntire a f ∧ b = erdosBeta a f}` via elementary discrete roots-of-unity orthogonality without measure-theory imports.
2. **`C51a/ScalingTheorem.lean`**: Formalizes the two-parameter family $f_{K,\varepsilon}$ of He & Tang (`[HT2026]`) and proves their Theorem 2.8 (`C51a.he_tang_lower_bound`) unconditionally from first principles via the bilateral Laurent scaling identity `h(K w) = (ε w) h(ε w)` and an elementary Hadamard `h(w)^m` discrete roots-of-unity annulus maximum-modulus argument.
3. **`C51a/MarkovLukacsCert.lean`**: Certifies the full cosine-series bound $|P_{K,\varepsilon}(\theta)| \le 10^{17} / 58507881967451358$ for all $\theta \in \mathbb{R}$ (`C51a.htCosSeries_bound`) in three stages:
   - **Step-by-step exact rational coefficient approximations**: Truncates the series at $N = 7$ ($n = 0, \dots, 7$) and approximates the powers $(\varepsilon/K)^k$ (`u_table`) and He–Tang coefficients $\mathrm{htCoeff}(K,\varepsilon,n) = (\varepsilon/K)^{n(n+1)/2}$ (`c_table`) with dyadic rationals of denominator $D = 2^{76}$. Exact rational arithmetic (`norm_num` in `u_step_bound`, `c_step_bound`) together with induction (`norm_u_err`, `norm_c_err`) bounds each coefficient error by $3/10^{22}$, giving a total uniform coefficient-approximation error over the 8 truncated terms of $2 \cdot 8 \cdot (3/10^{22}) = 48/10^{22} \le 5/10^{21}$.
   - **Full degree-15 polynomial decomposition on $[0, 1]$**: Using the odd-cosine Chebyshev relation $\cos((2n+1)\theta) = \cos\theta \cdot R_n(\cos^2\theta)$ with $x = \cos^2\theta \in [0, 1]$, the squared modulus of the rational truncation equals $Q(x)/D^2 = 4x(A(x)^2 + B(x)^2)/D^2$. Against the rational cap $Q_{\mathrm{cap}} = 292126696026785750750 / 10^{20}$, `margin_poly_nonneg` writes the exact degree-15 margin on $[0, 1]$ as
     $$Q_{\mathrm{cap}} - \frac{Q(x)}{D^2} = \alpha_{15}\, x^{15} + (1 - x)\!\left(F_0(x)^2 + F_1(x)^2 + \sum_{k=0}^{14} \beta_k\, x^k (1 - x)^{14-k}\right),$$
     consisting of a separate positive rational multiple of $x^{15}$, two weighted degree-7 rational squares $(1 - x)F_0(x)^2$ and $(1 - x)F_1(x)^2$, and 15 additional explicit nonnegative rational monomials $(1-x)\cdot \beta_k x^k (1-x)^{14-k}$ ($k = 0, \dots, 14$). This algebraic identity is checked by `ring`, nonnegativity on $[0, 1]$ follows by `positivity`, and exact rational arithmetic (`norm_num` + `nlinarith`) verifies $Q_{\mathrm{cap}} \le M_{\mathrm{poly}}^2$ where $M_{\mathrm{poly}} = 10^{17}/58507881967451358 - 31/10^{21}$, bounding the truncated sum's modulus by $M_{\mathrm{poly}}$.
   - **Geometric series tail bound and assembly**: For $n = k + 8$ ($k \ge 0$), $n(n+1)/2 \ge 36 + 9k$ implies that the omitted infinite tail is majorized by the geometric series $2 \sum_{k=0}^\infty K^{-(36+9k)} = 2 K^{-36}/(1 - K^{-9})$. Exact rational arithmetic (`norm_num` in `htCosSeries_tail_le`) verifies that this tail sum is at most $26/10^{21}$. Combining the truncation bound $M_{\mathrm{poly}}$, the coefficient-error bound $5/10^{21}$, and the tail bound $26/10^{21}$ via the triangle inequality yields $|P_{K,\varepsilon}(\theta)| \le M_{\mathrm{poly}} + 5/10^{21} + 26/10^{21} = 10^{17}/58507881967451358$, which is passed directly to `he_tang_lower_bound`.
4. **`C51a/MainProof.lean`, `Solution.lean`, & `AxiomAudit.lean`**: Feeds `htCosSeries_bound` into `he_tang_lower_bound` to obtain $\beta(f_{K,\varepsilon}) \ge 58507881967451358 / 10^{17}$, deduces the supremum bounds in `C51a.c51a_erdos_max_term_lower_bound` matching `Challenge.lean`, and audits axioms.

## Scope & Limitations

- The Lean proof certifies that the set $\{\beta(f) \mid f \text{ transcendental entire}\}$ of $\beta(f)$ values over all transcendental entire functions is bounded above (`BddAbove`) and that its supremum $C_{51a}$ is at least $58507881967451358 / 10^{17}$ (and strictly greater than $585078819674513478 / 10^{18}$), obtained by exhibiting one explicit transcendental entire witness function $f_{K,\varepsilon}$ in the He–Tang two-parameter family (this is a lower bound on the supremum $C_{51a}$, not a lower bound on $\beta(f)$ for each individual transcendental entire function).
- The proved lower bound does not determine the exact value of $C_{51a}$.
- Machine-checked by Lean 4.36.0 and independent kernels (`lake comparator`, `con-ron`, `nanoda_bin`).

## Building

```bash
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This work is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
