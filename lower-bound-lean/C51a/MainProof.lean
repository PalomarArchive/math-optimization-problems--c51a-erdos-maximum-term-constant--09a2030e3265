module

public import C51a.MarkovLukacsCert

@[expose] public section

namespace C51a

/-- Main theorem: `{β(f) | f transcendental entire}` is bounded above (`BddAbove`) and its
supremum satisfies `C_{51a} ≥ 58507881967451358 / 10^17 = 0.58507881967451358 > 0.585078819674513478`,
strictly exceeding both André Röhrig's recorded lower bound `0.5850788196744` (`[R2026b]`) on `C_{51a}`
and Arhan Canli's certified upper endpoint `0.585078819674513477028434145442` (`[Can2026d]`) for
`β(f_{K_R, ε_R})` of the specific `[R2026b]` He–Tang witness function. -/
theorem c51a_erdos_max_term_lower_bound_proof :
    BddAbove {b : ℝ | ∃ (a : ℕ → ℂ) (f : ℂ → ℂ), IsTranscendentalEntire a f ∧ b = erdosBeta a f} ∧
    (58507881967451358 : ℝ) / 100000000000000000 ≤ erdosMaxTermConst ∧
    (585078819674513478 : ℝ) / 1000000000000000000 < erdosMaxTermConst := by
  have hM1_pos : (0 : ℝ) < (100000000000000000 : ℝ) / 58507881967451358 := by norm_num
  have hbeta : (58507881967451358 : ℝ) / 100000000000000000 ≤
      erdosBeta (htCoeff K_val eps_val) (htEntire K_val eps_val) := by
    have h := he_tang_lower_bound K_val_gt_one norm_eps_val hM1_pos htCosSeries_bound
    have hinv : (1 : ℝ) / ((100000000000000000 : ℝ) / 58507881967451358) =
        (58507881967451358 : ℝ) / 100000000000000000 := by norm_num
    rwa [hinv] at h
  have hmem : erdosBeta (htCoeff K_val eps_val) (htEntire K_val eps_val) ∈
      {b : ℝ | ∃ (a : ℕ → ℂ) (f : ℂ → ℂ), IsTranscendentalEntire a f ∧ b = erdosBeta a f} :=
    ⟨htCoeff K_val eps_val, htEntire K_val eps_val,
      htEntire_isTranscendentalEntire K_val_gt_one norm_eps_val, rfl⟩
  have hle : (58507881967451358 : ℝ) / 100000000000000000 ≤ erdosMaxTermConst :=
    le_trans hbeta (le_csSup bddAbove_erdosBeta_set hmem)
  have hlt : (585078819674513478 : ℝ) / 1000000000000000000 < erdosMaxTermConst :=
    lt_of_lt_of_le (by norm_num) hle
  exact ⟨bddAbove_erdosBeta_set, hle, hlt⟩

end C51a
