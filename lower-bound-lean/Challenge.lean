module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# Palomar Challenge: Erdős Maximum-Term Constant `C_51a ≥ 58507881967451358 / 10^17`

Canonical problem statement matching `teorth/optimizationproblems` constant `51a` (Erdős Problem #513):
for transcendental entire functions `f(z) = ∑ a_n z^n`, `M(r, f) = max_{|z|=r} |f(z)|`,
`μ(r, f) = max_n |a_n| r^n`, `β(f) = liminf_{r → ∞} μ(r, f) / M(r, f)`, and
`C_51a = sSup {β(f) | f transcendental entire}`.
Proves `BddAbove` for `{β(f) | f transcendental entire}` and establishes the unconditional lower
bound `58507881967451358 / 10^17 ≤ C_51a`, together with the strict comparison
`585078819674513478 / 10^18 < C_51a`. The comparison threshold `585078819674513478 / 10^18`
exceeds both André Röhrig's recorded lower bound `C_51a ≥ 0.5850788196744` (`[R2026b]`, Sept. 2026,
`teorth/optimizationproblems` constant `51a`) and Arhan Canli's independently certified upper
endpoint `0.585078819674513477028434145442` (`[Can2026d]`, `teorth/optimizationproblems` PR #184)
for `β(f_{K_R, ε_R})` of the specific `[R2026b]` He–Tang witness function (not an upper bound on
`C_51a` itself).
-/

@[expose] public section

namespace C51a

/-- A function `f : ℂ → ℂ` is a transcendental entire function with Maclaurin series
`∑' n, a n * z ^ n` if the power series converges to `f z` for every `z : ℂ` and has
infinitely many nonzero coefficients. -/
def IsTranscendentalEntire (a : ℕ → ℂ) (f : ℂ → ℂ) : Prop :=
  (∀ z : ℂ, HasSum (fun n => a n * z ^ n) (f z)) ∧
  (∀ N : ℕ, ∃ n > N, a n ≠ 0)

/-- Maximum modulus `M(r, f) = max_{|z| = r} |f(z)|` on the circle of radius `r`. -/
noncomputable def maxModulus (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ z : ℂ, ‖z‖ = r ∧ x = ‖f z‖}

/-- Maximum term `μ(r, f) = max_{n ≥ 0} |a_n| r^n` of the power series at radius `r`. -/
noncomputable def maxTerm (a : ℕ → ℂ) (r : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ n : ℕ, x = ‖a n‖ * r ^ n}

/-- Erdős's lower ratio `β(f) = liminf_{r → ∞} μ(r, f) / M(r, f)`. -/
noncomputable def erdosBeta (a : ℕ → ℂ) (f : ℂ → ℂ) : ℝ :=
  Filter.liminf (fun r : ℝ => maxTerm a r / maxModulus f r) Filter.atTop

/-- The Erdős maximum-term constant `C_{51a}` (Erdős Problem #513), defined as the
supremum of `β(f)` over all transcendental entire functions `f`. -/
noncomputable def erdosMaxTermConst : ℝ :=
  sSup {b : ℝ | ∃ (a : ℕ → ℂ) (f : ℂ → ℂ), IsTranscendentalEntire a f ∧ b = erdosBeta a f}

/-- Unconditional lower bound on `C_{51a}`: proves that `{β(f) | f transcendental entire}` is
bounded above and that its supremum `C_{51a}` satisfies
`58507881967451358 / 10^17 ≤ C_{51a}` and `585078819674513478 / 10^18 < C_{51a}`.
The benchmark `585078819674513478 / 10^18 = 0.585078819674513478` strictly exceeds both:
- André Röhrig's recorded lower bound `C_{51a} ≥ 0.5850788196744` (`[R2026b]`, Sept. 2026,
  using the He–Tang family with `K_R = 3.5681854310698435`, `α_R = 3.9615431126097391`), and
- Arhan Canli's certified upper endpoint `0.585078819674513477028434145442` (`[Can2026d]`,
  `teorth/optimizationproblems` PR #184, 2026) of the enclosure
  `β(f_{K_R, ε_R}) ∈ [0.585078819674513477028433803123, 0.585078819674513477028434145442]`
  for that specific `[R2026b]` witness function (not an upper bound on `C_{51a}` itself). -/
theorem c51a_erdos_max_term_lower_bound :
    BddAbove {b : ℝ | ∃ (a : ℕ → ℂ) (f : ℂ → ℂ), IsTranscendentalEntire a f ∧ b = erdosBeta a f} ∧
    (58507881967451358 : ℝ) / 100000000000000000 ≤ erdosMaxTermConst ∧
    (585078819674513478 : ℝ) / 1000000000000000000 < erdosMaxTermConst := by
  sorry

end C51a
