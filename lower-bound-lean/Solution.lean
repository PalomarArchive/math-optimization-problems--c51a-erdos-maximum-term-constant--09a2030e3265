module

public import C51a

@[expose] public section

namespace C51a

theorem c51a_erdos_max_term_lower_bound :
    BddAbove {b : ℝ | ∃ (a : ℕ → ℂ) (f : ℂ → ℂ), IsTranscendentalEntire a f ∧ b = erdosBeta a f} ∧
    (58507881967451358 : ℝ) / 100000000000000000 ≤ erdosMaxTermConst ∧
    (585078819674513478 : ℝ) / 1000000000000000000 < erdosMaxTermConst :=
  c51a_erdos_max_term_lower_bound_proof

end C51a
