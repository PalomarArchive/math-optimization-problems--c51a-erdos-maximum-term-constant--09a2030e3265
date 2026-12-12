module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Order.LiminfLimsup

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

/-- Elementary discrete roots-of-unity orthogonality (zero MeasureTheory):
`∑_{j=0}^{N-1} exp(2πi · d · j / N) = N` if `N ∣ d`, and `0` otherwise. -/
lemma sum_roots_of_unity (N : ℕ) (hN : 0 < N) (d : ℤ) :
    ∑ j ∈ Finset.range N,
        Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (j : ℂ) / (N : ℂ)) =
      if (N : ℤ) ∣ d then (N : ℂ) else 0 := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (N : ℂ))
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hpow : ∀ j : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (j : ℂ) / (N : ℂ)) = z ^ j := by
    intro j
    dsimp only [z]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  split_ifs with hd
  · obtain ⟨k, rfl⟩ := hd
    have hz1 : z = 1 := by
      dsimp only [z]
      have harg : 2 * Real.pi * Complex.I * (((N : ℤ) * k : ℤ) : ℂ) / (N : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hN0]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hz1]
  · have hz_ne : z ≠ 1 := by
      intro hz1
      have hre : z.re = 1 := by rw [hz1]; simp
      have hz_eq : z = Complex.exp ((((2 * Real.pi * (d : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I) := by
        dsimp only [z]; congr 1; push_cast; ring
      rw [hz_eq, Complex.exp_ofReal_mul_I_re, Real.cos_eq_one_iff] at hre
      obtain ⟨k, hk⟩ := hre
      have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have h2pi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
      have hmul : (2 * Real.pi) * (d : ℝ) = (2 * Real.pi) * ((k : ℝ) * (N : ℝ)) := by
        have h1 : (k : ℝ) * (2 * Real.pi) * (N : ℝ) = 2 * Real.pi * (d : ℝ) := by
          have := (eq_div_iff hNr).mp hk
          linarith
        linarith
      have hdk : (d : ℝ) = (((N : ℤ) * k : ℤ) : ℝ) := by
        have := mul_left_cancel₀ h2pi hmul
        push_cast; linarith
      exact hd ⟨k, by exact_mod_cast hdk⟩
    have hzN : z ^ N = 1 := by
      dsimp only [z]
      rw [← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (2 * Real.pi * Complex.I * (d : ℂ) / (N : ℂ)) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hN0]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom_all : ∀ k : ℕ, (∑ j ∈ Finset.range k, z ^ j) * (z - 1) = z ^ k - 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
        ring
    have hgeom := hgeom_all N
    rw [hzN, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz_ne)

lemma norm_exp_two_pi_I_mul_real (t : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))‖ = 1 := by
  have h : 2 * Real.pi * Complex.I * (t : ℂ) = (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

lemma summable_norm_mul_pow_of_entire {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hsum : ∀ z : ℂ, HasSum (fun n => a n * z ^ n) (f z)) {r : ℝ} (hr : 0 ≤ r) :
    Summable (fun n : ℕ => ‖a n‖ * r ^ n) := by
  have hR1 : Summable (fun n : ℕ => a n * ((r + 1 : ℝ) : ℂ) ^ n) :=
    (hsum (r + 1 : ℝ)).summable
  obtain ⟨C, hC⟩ := hR1.tendsto_atTop_zero.norm.bddAbove_range
  have hq_nonneg : 0 ≤ r / (r + 1) := by positivity
  have hq_lt : r / (r + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hu : Summable (fun n : ℕ => max C 0 * (r / (r + 1)) ^ n) :=
    (summable_geometric_of_lt_one hq_nonneg hq_lt).mul_left (max C 0)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hu
  have hcn : ‖a n‖ * (r + 1) ^ n ≤ max C 0 := by
    have h1 : ‖a n * ((r + 1 : ℝ) : ℂ) ^ n‖ ≤ C := hC ⟨n, rfl⟩
    have hnorm : ‖a n * ((r + 1 : ℝ) : ℂ) ^ n‖ = ‖a n‖ * (r + 1) ^ n := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ r + 1)]
    rw [hnorm] at h1
    exact le_trans h1 (le_max_left _ _)
  have h2 : ‖a n‖ * r ^ n = (‖a n‖ * (r + 1) ^ n) * (r / (r + 1)) ^ n := by
    rw [div_pow]; field_simp
  rw [h2]
  exact mul_le_mul_of_nonneg_right hcn (pow_nonneg hq_nonneg n)

lemma bddAbove_circle_of_entire {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hsum : ∀ z : ℂ, HasSum (fun n => a n * z ^ n) (f z)) {r : ℝ} (hr : 0 ≤ r) :
    BddAbove {x : ℝ | ∃ z : ℂ, ‖z‖ = r ∧ x = ‖f z‖} := by
  have hsn := summable_norm_mul_pow_of_entire hsum hr
  refine ⟨∑' n : ℕ, ‖a n‖ * r ^ n, ?_⟩
  rintro x ⟨z, hz, rfl⟩
  have hz_sum : Summable (fun n : ℕ => ‖a n * z ^ n‖) := by
    simpa [norm_mul, norm_pow, hz] using hsn
  rw [← (hsum z).tsum_eq]
  calc ‖∑' n : ℕ, a n * z ^ n‖
      ≤ ∑' n : ℕ, ‖a n * z ^ n‖ := norm_tsum_le_tsum_norm hz_sum
    _ = ∑' n : ℕ, ‖a n‖ * r ^ n := by simp_rw [norm_mul, norm_pow, hz]

/-- **Elementary Cauchy inequality via finite roots-of-unity averaging (zero MeasureTheory)**:
for every entire function `f(z) = ∑ a_n z^n`, every `r > 0`, and every `n : ℕ`,
`‖a n‖ * r ^ n ≤ maxModulus f r`. -/
lemma norm_coeff_mul_pow_le_maxModulus {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hsum : ∀ z : ℂ, HasSum (fun n => a n * z ^ n) (f z)) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ‖a n‖ * r ^ n ≤ maxModulus f r := by
  have hsn : Summable (fun m : ℕ => ‖a m‖ * r ^ m) := summable_norm_mul_pow_of_entire hsum hr.le
  have hbdd : BddAbove {x : ℝ | ∃ z : ℂ, ‖z‖ = r ∧ x = ‖f z‖} :=
    bddAbove_circle_of_entire hsum hr.le
  -- Show `‖a n‖ * r ^ n ≤ maxModulus f r + ε` for every `ε > 0`
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- Choose `N > n` such that the tail `∑_{m ≥ N} ‖a m‖ * r ^ m < ε`
  have htend : Filter.Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, ‖a m‖ * r ^ m)
      Filter.atTop (nhds (∑' m : ℕ, ‖a m‖ * r ^ m)) := hsn.hasSum.tendsto_sum_nat
  have hev := (Metric.tendsto_atTop.mp htend) ε hε
  obtain ⟨N₀, hN₀⟩ := hev
  let N : ℕ := max N₀ (n + 1)
  have hN_pos : 0 < N := by omega
  have hN_gt : n < N := by omega
  have htail_lt : ∑' k : ℕ, ‖a (k + N)‖ * r ^ (k + N) < ε := by
    have hsplit := hsn.sum_add_tsum_nat_add N
    have hdist := hN₀ N (le_max_left _ _)
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  let ω : ℕ → ℂ := fun j => Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))
  have hω_norm : ∀ j : ℕ, ‖ω j‖ = 1 := by
    intro j
    have : 2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ) =
        2 * Real.pi * Complex.I * (((j : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    dsimp only [ω]; rw [this]; exact norm_exp_two_pi_I_mul_real _
  let ωinv : ℕ → ℂ := fun j => Complex.exp (2 * Real.pi * Complex.I * (-(n : ℤ) : ℂ) * (j : ℂ) / (N : ℂ))
  have hωinv_norm : ∀ j : ℕ, ‖ωinv j‖ = 1 := by
    intro j
    have : 2 * Real.pi * Complex.I * (-(n : ℤ) : ℂ) * (j : ℂ) / (N : ℂ) =
        2 * Real.pi * Complex.I * ((((-(n : ℝ)) * (j : ℝ) / (N : ℝ) : ℝ)) : ℂ) := by
      push_cast; ring
    dsimp only [ωinv]; rw [this]; exact norm_exp_two_pi_I_mul_real _
  let S : ℂ := ((N : ℂ)⁻¹) * ∑ j ∈ Finset.range N, f ((r : ℂ) * ω j) * ωinv j
  -- Step 1: `‖S‖ ≤ maxModulus f r`
  have hS_le : ‖S‖ ≤ maxModulus f r := by
    have hterm_le : ∀ j ∈ Finset.range N, ‖f ((r : ℂ) * ω j) * ωinv j‖ ≤ maxModulus f r := by
      intro j _
      rw [norm_mul, hωinv_norm j, mul_one]
      refine le_csSup hbdd ⟨(r : ℂ) * ω j, ?_, rfl⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, hω_norm j, mul_one]
    have hsum_le : ‖∑ j ∈ Finset.range N, f ((r : ℂ) * ω j) * ωinv j‖ ≤ (N : ℝ) * maxModulus f r := by
      calc ‖∑ j ∈ Finset.range N, f ((r : ℂ) * ω j) * ωinv j‖
          ≤ ∑ j ∈ Finset.range N, ‖f ((r : ℂ) * ω j) * ωinv j‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range N, maxModulus f r := Finset.sum_le_sum hterm_le
        _ = (N : ℝ) * maxModulus f r := by simp
    dsimp only [S]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    calc (N : ℝ)⁻¹ * ‖∑ j ∈ Finset.range N, f ((r : ℂ) * ω j) * ωinv j‖
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * maxModulus f r) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hNr.le)
      _ = maxModulus f r := inv_mul_cancel_left₀ hNr.ne' _
  -- Step 2: Expand `S` as a convergent series in `m`
  let avg : ℕ → ℂ := fun m =>
    (N : ℂ)⁻¹ * ∑ j ∈ Finset.range N,
      Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (j : ℂ) / (N : ℂ))
  have havg_norm : ∀ m : ℕ, ‖avg m‖ ≤ 1 := by
    intro m
    dsimp only [avg]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hs1 : ‖∑ j ∈ Finset.range N,
        Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (j : ℂ) / (N : ℂ))‖ ≤ (N : ℝ) := by
      calc _ ≤ ∑ j ∈ Finset.range N,
            ‖Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (j : ℂ) / (N : ℂ))‖ :=
              norm_sum_le _ _
        _ = ∑ _j ∈ Finset.range N, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have harg : 2 * Real.pi * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (j : ℂ) / (N : ℂ) =
                2 * Real.pi * Complex.I * (((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
              push_cast; ring
            rw [harg]; exact norm_exp_two_pi_I_mul_real _
        _ = (N : ℝ) := by simp
    calc (N : ℝ)⁻¹ * _ ≤ (N : ℝ)⁻¹ * (N : ℝ) := mul_le_mul_of_nonneg_left hs1 (inv_nonneg.mpr hNr.le)
      _ = 1 := inv_mul_cancel₀ hNr.ne'
  have hS_hasSum : HasSum (fun m : ℕ => a m * (r : ℂ) ^ m * avg m) S := by
    have heach : ∀ j ∈ Finset.range N,
        HasSum (fun m : ℕ => (N : ℂ)⁻¹ * (a m * ((r : ℂ) * ω j) ^ m * ωinv j))
          ((N : ℂ)⁻¹ * (f ((r : ℂ) * ω j) * ωinv j)) := by
      intro j _
      exact ((hsum ((r : ℂ) * ω j)).mul_right (ωinv j)).mul_left ((N : ℂ)⁻¹)
    have hfin := hasSum_sum heach
    have hS_eq : ∑ j ∈ Finset.range N, (N : ℂ)⁻¹ * (f ((r : ℂ) * ω j) * ωinv j) = S := by
      rw [← Finset.mul_sum]
    rw [hS_eq] at hfin
    refine hfin.congr_fun fun m => ?_
    dsimp only [avg]
    rw [← Finset.mul_sum, mul_left_comm (a m * (r : ℂ) ^ m) ((N : ℂ)⁻¹), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [ω, ωinv]
    rw [mul_pow, ← Complex.exp_nat_mul]
    have hexp : Complex.exp ((m : ℂ) * (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * (-(n : ℤ) : ℂ) * (j : ℂ) / (N : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (j : ℂ) / (N : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    symm
    calc a m * ((r : ℂ) ^ m * Complex.exp ((m : ℂ) * (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ)))) *
          Complex.exp (2 * Real.pi * Complex.I * (-(n : ℤ) : ℂ) * (j : ℂ) / (N : ℂ))
        = a m * (r : ℂ) ^ m *
          (Complex.exp ((m : ℂ) * (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))) *
           Complex.exp (2 * Real.pi * Complex.I * (-(n : ℤ) : ℂ) * (j : ℂ) / (N : ℂ))) := by ring
      _ = a m * (r : ℂ) ^ m *
          Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (j : ℂ) / (N : ℂ)) := by
          rw [hexp]
  -- Step 3: Split at `N`: finite sum = `a n * r ^ n`, tail norm `< ε`
  have hS_split : S = a n * (r : ℂ) ^ n + ∑' k : ℕ, a (k + N) * (r : ℂ) ^ (k + N) * avg (k + N) := by
    rw [← hS_hasSum.tsum_eq, ← hS_hasSum.summable.sum_add_tsum_nat_add N]
    congr 1
    have hcoll : ∀ m ∈ Finset.range N, a m * (r : ℂ) ^ m * avg m =
        if m = n then a n * (r : ℂ) ^ n else 0 := by
      intro m hm
      have hmN : m < N := Finset.mem_range.mp hm
      dsimp only [avg]
      rw [sum_roots_of_unity N hN_pos ((m : ℤ) - (n : ℤ))]
      have hdvd_iff : ((N : ℤ) ∣ (m : ℤ) - (n : ℤ)) ↔ m = n := by
        constructor
        · rintro ⟨q, hq⟩
          have hq0 : q = 0 := by
            by_contra hne
            have h1 : (N : ℤ) ≤ |(N : ℤ) * q| := by
              rw [abs_mul, abs_of_pos (Int.natCast_pos.mpr hN_pos)]
              have : 1 ≤ |q| := Int.one_le_abs hne
              nlinarith
            have h2 : |(m : ℤ) - (n : ℤ)| < (N : ℤ) := by
              rw [abs_lt]; omega
            rw [hq] at h2
            omega
          subst hq0; omega
        · rintro rfl; exact ⟨0, by simp⟩
      by_cases hmn : m = n
      · subst hmn
        have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
        simp [inv_mul_cancel₀ hNc]
      · have hnd : ¬ ((N : ℤ) ∣ (m : ℤ) - (n : ℤ)) := fun h => hmn (hdvd_iff.mp h)
        simp [hmn, hnd]
    rw [Finset.sum_congr rfl hcoll, Finset.sum_ite_eq' _ _]
    simp [Finset.mem_range.mpr hN_gt]
  have htail_norm : ‖∑' k : ℕ, a (k + N) * (r : ℂ) ^ (k + N) * avg (k + N)‖ ≤
      ∑' k : ℕ, ‖a (k + N)‖ * r ^ (k + N) := by
    have hsn_shift : Summable (fun k : ℕ => ‖a (k + N)‖ * r ^ (k + N)) :=
      hsn.comp_injective (add_left_injective N)
    have hterm_le : ∀ k : ℕ, ‖a (k + N) * (r : ℂ) ^ (k + N) * avg (k + N)‖ ≤
        ‖a (k + N)‖ * r ^ (k + N) := by
      intro k
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right (by positivity) (havg_norm (k + N))
    have hsn_t : Summable (fun k : ℕ => ‖a (k + N) * (r : ℂ) ^ (k + N) * avg (k + N)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hsn_shift
    exact le_trans (norm_tsum_le_tsum_norm hsn_t) (hsn_t.tsum_le_tsum hterm_le hsn_shift)
  have hdiff : a n * (r : ℂ) ^ n = S - ∑' k : ℕ, a (k + N) * (r : ℂ) ^ (k + N) * avg (k + N) := by
    rw [hS_split]; ring
  have hnorm_an : ‖a n‖ * r ^ n = ‖a n * (r : ℂ) ^ n‖ := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
  calc ‖a n‖ * r ^ n
      = ‖S - ∑' k : ℕ, a (k + N) * (r : ℂ) ^ (k + N) * avg (k + N)‖ := by rw [hnorm_an, hdiff]
    _ ≤ ‖S‖ + ‖∑' k : ℕ, a (k + N) * (r : ℂ) ^ (k + N) * avg (k + N)‖ := norm_sub_le _ _
    _ ≤ maxModulus f r + ∑' k : ℕ, ‖a (k + N)‖ * r ^ (k + N) := add_le_add hS_le htail_norm
    _ ≤ maxModulus f r + ε := by linarith

lemma maxTerm_le_maxModulus {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hsum : ∀ z : ℂ, HasSum (fun n => a n * z ^ n) (f z)) {r : ℝ} (hr : 0 < r) :
    maxTerm a r ≤ maxModulus f r := by
  apply csSup_le
  · exact ⟨‖a 0‖ * r ^ 0, 0, rfl⟩
  · rintro x ⟨n, rfl⟩
    exact norm_coeff_mul_pow_le_maxModulus hsum hr n

lemma maxModulus_nonneg {f : ℂ → ℂ} {r : ℝ} (hr : 0 ≤ r) : 0 ≤ maxModulus f r := by
  by_cases hbdd : BddAbove {x : ℝ | ∃ z : ℂ, ‖z‖ = r ∧ x = ‖f z‖}
  · refine le_trans (norm_nonneg (f (r : ℂ))) (le_csSup hbdd ?_)
    refine ⟨(r : ℂ), ?_, rfl⟩
    rw [Complex.norm_real, Real.norm_of_nonneg hr]
  · rw [maxModulus, Real.sSup_of_not_bddAbove hbdd]

lemma ratio_le_one {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hsum : ∀ z : ℂ, HasSum (fun n => a n * z ^ n) (f z)) {r : ℝ} (hr : 0 < r) :
    maxTerm a r / maxModulus f r ≤ 1 := by
  have hM : 0 ≤ maxModulus f r := maxModulus_nonneg hr.le
  rcases hM.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  · exact (div_le_one hpos).2 (maxTerm_le_maxModulus hsum hr)

lemma ratio_nonneg {a : ℕ → ℂ} {f : ℂ → ℂ} {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ maxTerm a r / maxModulus f r := by
  apply div_nonneg _ (maxModulus_nonneg hr)
  by_cases hbdd : BddAbove {x : ℝ | ∃ n : ℕ, x = ‖a n‖ * r ^ n}
  · exact le_trans (by positivity) (le_csSup hbdd ⟨0, rfl⟩)
  · rw [maxTerm, Real.sSup_of_not_bddAbove hbdd]

lemma erdosBeta_le_one {a : ℕ → ℂ} {f : ℂ → ℂ}
    (h : IsTranscendentalEntire a f) : erdosBeta a f ≤ 1 := by
  unfold erdosBeta
  have hle : ∀ᶠ r : ℝ in Filter.atTop, maxTerm a r / maxModulus f r ≤ 1 :=
    Filter.eventually_atTop.mpr ⟨1, fun r hr => ratio_le_one h.1 (by linarith)⟩
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun r : ℝ => maxTerm a r / maxModulus f r) :=
    ⟨0, Filter.eventually_map.mpr
      (Filter.eventually_atTop.mpr ⟨0, fun r hr => ratio_nonneg hr⟩)⟩
  exact Filter.liminf_le_of_frequently_le hle.frequently hbdd

lemma bddAbove_erdosBeta_set :
    BddAbove {b : ℝ | ∃ (a : ℕ → ℂ) (f : ℂ → ℂ), IsTranscendentalEntire a f ∧ b = erdosBeta a f} := by
  refine ⟨1, ?_⟩
  rintro b ⟨a, f, hf, rfl⟩
  exact erdosBeta_le_one hf

end C51a
