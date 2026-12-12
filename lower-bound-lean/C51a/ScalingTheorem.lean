module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Order.LiminfLimsup
public import C51a.Defs

@[expose] public section

namespace C51a

/-- Triangular numbers `T(n) = n(n+1)/2`. -/
def tri (n : ℕ) : ℕ := n * (n + 1) / 2

lemma tri_zero : tri 0 = 0 := rfl

lemma tri_succ (n : ℕ) : tri (n + 1) = tri n + (n + 1) := by
  unfold tri
  have h1 : 2 ∣ n * (n + 1) := Nat.even_mul_succ_self n |>.two_dvd
  have h2 : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
  rw [h2, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

/-- He–Tang power-series coefficient `a_n = (ε / K)^{T(n)}`. -/
noncomputable def htCoeff (K : ℝ) (eps : ℂ) (n : ℕ) : ℂ :=
  (eps / (K : ℂ)) ^ tri n

/-- He–Tang entire function `f(z) = ∑' n, a_n z^n`. -/
noncomputable def htEntire (K : ℝ) (eps : ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, htCoeff K eps n * z ^ n

/-- Bilateral Laurent series `h(w) = ∑_{n≥0} a_n w^n + ∑_{n≥0} a_n w^{-(n+1)}`. -/
noncomputable def htLaurent (K : ℝ) (eps : ℂ) (w : ℂ) : ℂ :=
  (∑' n : ℕ, htCoeff K eps n * w ^ n) + (∑' n : ℕ, htCoeff K eps n * w⁻¹ ^ (n + 1))

/-- Cosine series `P(θ) = 2 ∑_{n≥0} (ε / K)^{T(n)} cos((2n+1) θ)`. -/
noncomputable def htCosSeries (K : ℝ) (eps : ℂ) (θ : ℝ) : ℂ :=
  2 * ∑' n : ℕ, htCoeff K eps n * (Real.cos ((2 * n + 1 : ℕ) * θ) : ℂ)

lemma norm_htCoeff {K : ℝ} (hK : 1 < K) {eps : ℂ} (heps : ‖eps‖ = 1) (n : ℕ) :
    ‖htCoeff K eps n‖ = K⁻¹ ^ tri n := by
  unfold htCoeff
  rw [norm_pow, norm_div, heps, Complex.norm_real, Real.norm_of_nonneg (by linarith), one_div]

lemma htCoeff_ne_zero {K : ℝ} (hK : 1 < K) {eps : ℂ} (heps : ‖eps‖ = 1) (n : ℕ) :
    htCoeff K eps n ≠ 0 := by
  intro h
  have hn := norm_htCoeff hK heps n
  rw [h, norm_zero] at hn
  have hpos : 0 < K⁻¹ ^ tri n := pow_pos (inv_pos.mpr (by linarith)) _
  linarith

/-- Uniform summable majorant for `‖a_n w^n‖` on `‖w‖ ≤ R`. -/
lemma summable_htCoeff_mul_pow {K : ℝ} (hK : 1 < K) {eps : ℂ} (heps : ‖eps‖ = 1) (R : ℝ)
    (hR : 0 ≤ R) :
    Summable (fun n : ℕ => ‖htCoeff K eps n‖ * R ^ n) := by
  have hKpos : 0 < K := by linarith
  have hinv_lt : K⁻¹ < 1 := inv_lt_one_of_one_lt₀ hK
  obtain ⟨M, hM⟩ : ∃ M : ℕ, R ≤ K ^ M := by
    have hlim : Filter.Tendsto (fun m : ℕ => K ^ m) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hK
    obtain ⟨M, hM⟩ := (Filter.tendsto_atTop.mp hlim R).exists
    exact ⟨M, hM⟩
  refine Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ => K⁻¹ ^ n)
    (summable_geometric_of_lt_one (inv_nonneg.mpr hKpos.le) hinv_lt) ?_
  filter_upwards [Filter.eventually_ge_atTop (2 * M + 2)] with n hn
  rw [Real.norm_of_nonneg (by positivity), norm_htCoeff hK heps n]
  have htri : M * n + n ≤ tri n := by
    unfold tri
    have : 2 * (M * n + n) ≤ n * (n + 1) := by nlinarith
    omega
  have hRn : R ^ n ≤ (K ^ M) ^ n := pow_le_pow_left₀ hR hM n
  have hKM : (K ^ M) ^ n = K ^ (M * n) := (pow_mul K M n).symm
  have hpow : K⁻¹ ^ tri n * K ^ (M * n) ≤ K⁻¹ ^ n := by
    rw [inv_pow, inv_pow, ← div_eq_inv_mul, div_le_iff₀ (pow_pos hKpos _),
      inv_mul_eq_div, le_div_iff₀ (pow_pos hKpos _)]
    have : K ^ (M * n) * K ^ n = K ^ (M * n + n) := (pow_add K (M * n) n).symm
    rw [this]
    exact pow_le_pow_right₀ hK.le htri
  calc K⁻¹ ^ tri n * R ^ n
      ≤ K⁻¹ ^ tri n * (K ^ M) ^ n := mul_le_mul_of_nonneg_left hRn (by positivity)
    _ = K⁻¹ ^ tri n * K ^ (M * n) := by rw [hKM]
    _ ≤ K⁻¹ ^ n := hpow

lemma htEntire_isTranscendentalEntire {K : ℝ} (hK : 1 < K) {eps : ℂ} (heps : ‖eps‖ = 1) :
    IsTranscendentalEntire (htCoeff K eps) (htEntire K eps) := by
  refine ⟨fun z => ?_, fun N => ⟨N + 1, by omega, htCoeff_ne_zero hK heps (N + 1)⟩⟩
  have hsum_norm : Summable (fun n : ℕ => ‖htCoeff K eps n * z ^ n‖) := by
    simp_rw [norm_mul, norm_pow]
    exact summable_htCoeff_mul_pow hK heps ‖z‖ (norm_nonneg z)
  exact hsum_norm.of_norm.hasSum

/-- Fundamental scaling identity: `h(K w) = (ε w) * h(ε w)` for all `w ≠ 0`. -/
lemma htLaurent_scale {K : ℝ} (hK : 1 < K) {eps : ℂ} (heps : ‖eps‖ = 1)
    {w : ℂ} (hw : w ≠ 0) :
    htLaurent K eps ((K : ℂ) * w) = (eps * w) * htLaurent K eps (eps * w) := by
  have hK0 : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have heps0 : eps ≠ 0 := by intro h; rw [h, norm_zero] at heps; norm_num at heps
  have hew0 : eps * w ≠ 0 := mul_ne_zero heps0 hw
  have hs1 : Summable (fun n : ℕ => htCoeff K eps n * ((K : ℂ) * w) ^ n) :=
    (Summable.of_norm (by
      simp_rw [norm_mul, norm_pow]; exact summable_htCoeff_mul_pow hK heps _ (norm_nonneg _)))
  have hs4 : Summable (fun n : ℕ => htCoeff K eps n * (eps * w)⁻¹ ^ (n + 1)) := by
    refine Summable.of_norm ?_
    simp_rw [norm_mul, norm_pow]
    have h := summable_htCoeff_mul_pow hK heps ‖(eps * w)⁻¹‖ (norm_nonneg _)
    simpa [pow_succ, mul_assoc] using h.mul_right ‖(eps * w)⁻¹‖
  have hL1 : ∑' n : ℕ, htCoeff K eps n * ((K : ℂ) * w) ^ n =
      1 + ∑' n : ℕ, (eps * w) * (htCoeff K eps n * (eps * w) ^ n) := by
    rw [hs1.tsum_eq_zero_add]
    congr 1
    · simp [htCoeff, tri_zero]
    · refine tsum_congr fun n => ?_
      simp only [htCoeff, tri_succ, pow_add, div_pow, mul_pow]
      field_simp [hK0]
  have hR2 : (eps * w) * ∑' n : ℕ, htCoeff K eps n * (eps * w)⁻¹ ^ (n + 1) =
      1 + ∑' n : ℕ, htCoeff K eps n * ((K : ℂ) * w)⁻¹ ^ (n + 1) := by
    rw [hs4.tsum_eq_zero_add, mul_add]
    congr 1
    · simp only [htCoeff, tri_zero, pow_zero, one_mul, zero_add, pow_one, mul_inv_cancel₀ hew0]
    · rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      simp only [htCoeff, tri_succ, pow_add, div_pow, inv_pow, mul_pow]
      field_simp [hK0, heps0, hw]
  unfold htLaurent
  rw [hL1, mul_add, hR2, ← tsum_mul_left]
  ring

/-- Exact norm scaling across powers of `K`:
`‖h(K^m w)‖ = ‖a_m‖ * (K^m ‖w‖)^m * ‖h(ε^m w)‖` for `w ≠ 0`. -/
lemma norm_htLaurent_pow_mul {K : ℝ} (hK : 1 < K) {eps : ℂ} (heps : ‖eps‖ = 1) :
    ∀ (m : ℕ) (w : ℂ), w ≠ 0 →
      ‖htLaurent K eps ((K : ℂ) ^ m * w)‖ =
        ‖htCoeff K eps m‖ * (K ^ m * ‖w‖) ^ m * ‖htLaurent K eps (eps ^ m * w)‖ := by
  intro m
  induction m with
  | zero =>
    intro w _
    simp [htCoeff, tri_zero]
  | succ m ih =>
    intro w hw
    have heps0 : eps ≠ 0 := by intro h; rw [h, norm_zero] at heps; norm_num at heps
    have hK0 : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hKpos : 0 < K := by linarith
    have harg : (K : ℂ) ^ (m + 1) * w = (K : ℂ) * ((K : ℂ) ^ m * w) := by ring
    rw [harg, htLaurent_scale hK heps (mul_ne_zero (pow_ne_zero m hK0) hw), norm_mul, norm_mul,
      heps, one_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hKpos.le]
    have hcomm : eps * ((K : ℂ) ^ m * w) = (K : ℂ) ^ m * (eps * w) := by ring
    rw [hcomm, ih (eps * w) (mul_ne_zero heps0 hw)]
    have hnorm_ew : ‖eps * w‖ = ‖w‖ := by rw [norm_mul, heps, one_mul]
    have hpow_ew : eps ^ m * (eps * w) = eps ^ (m + 1) * w := by ring
    rw [hnorm_ew, hpow_ew, norm_htCoeff hK heps m, norm_htCoeff hK heps (m + 1), tri_succ,
      mul_pow, mul_pow]
    have hK_tri : K⁻¹ ^ (tri m + (m + 1)) = K⁻¹ ^ tri m * K⁻¹ ^ (m + 1) := pow_add _ _ _
    have hK_pow : K ^ m * (K ^ m) ^ m * K ^ (m + 1) = (K ^ (m + 1)) ^ (m + 1) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1; ring
    have hK_step : K ^ m * (K ^ m) ^ m = K⁻¹ ^ (m + 1) * (K ^ (m + 1)) ^ (m + 1) := by
      have hne : K ^ (m + 1) ≠ 0 := pow_ne_zero _ hKpos.ne'
      rw [inv_pow, ← hK_pow, mul_comm (K ^ m * (K ^ m) ^ m), ← mul_assoc, inv_mul_cancel₀ hne,
        one_mul]
    rw [hK_tri]
    have hB_step : ‖w‖ * ‖w‖ ^ m = ‖w‖ ^ (m + 1) := (pow_succ' ‖w‖ m).symm
    calc K ^ m * ‖w‖ * (K⁻¹ ^ tri m * ((K ^ m) ^ m * ‖w‖ ^ m) *
            ‖htLaurent K eps (eps ^ (m + 1) * w)‖)
        = K⁻¹ ^ tri m * (K ^ m * (K ^ m) ^ m) * (‖w‖ * ‖w‖ ^ m) *
            ‖htLaurent K eps (eps ^ (m + 1) * w)‖ := by ring
      _ = K⁻¹ ^ tri m * (K⁻¹ ^ (m + 1) * (K ^ (m + 1)) ^ (m + 1)) * ‖w‖ ^ (m + 1) *
            ‖htLaurent K eps (eps ^ (m + 1) * w)‖ := by rw [hK_step, hB_step]
      _ = K⁻¹ ^ tri m * K⁻¹ ^ (m + 1) * ((K ^ (m + 1)) ^ (m + 1) * ‖w‖ ^ (m + 1)) *
            ‖htLaurent K eps (eps ^ (m + 1) * w)‖ := by ring

/-- Exact pairing on the unit circle: `‖h(e^{2iθ})‖ = ‖P(θ)‖`. -/
lemma norm_htLaurent_unit_circle {K : ℝ} (hK : 1 < K) {eps : ℂ} (heps : ‖eps‖ = 1) (θ : ℝ) :
    ‖htLaurent K eps (Complex.exp (2 * Complex.I * (θ : ℂ)))‖ = ‖htCosSeries K eps θ‖ := by
  let w : ℂ := Complex.exp (2 * Complex.I * (θ : ℂ))
  have hs1 : Summable (fun n : ℕ => htCoeff K eps n * w ^ n) :=
    Summable.of_norm (by
      simp_rw [norm_mul, norm_pow]
      exact summable_htCoeff_mul_pow hK heps ‖w‖ (norm_nonneg _))
  have hs2 : Summable (fun n : ℕ => htCoeff K eps n * w⁻¹ ^ (n + 1)) := by
    refine Summable.of_norm ?_
    simp_rw [norm_mul, norm_pow]
    have h := summable_htCoeff_mul_pow hK heps ‖w⁻¹‖ (norm_nonneg _)
    simpa [pow_succ, mul_assoc] using h.mul_right ‖w⁻¹‖
  have hpair : htLaurent K eps w =
      Complex.exp (-(Complex.I * (θ : ℂ))) * htCosSeries K eps θ := by
    unfold htLaurent htCosSeries
    rw [← hs1.tsum_add hs2, ← mul_assoc, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have hcos : (2 : ℂ) * (Real.cos ((2 * n + 1 : ℕ) * θ) : ℂ) =
        Complex.exp ((((2 * n + 1 : ℕ) * θ : ℝ) : ℂ) * Complex.I) +
        Complex.exp (-((((2 * n + 1 : ℕ) * θ : ℝ) : ℂ) * Complex.I)) := by
      rw [Complex.ofReal_cos, Complex.cos, neg_mul]
      ring
    have h1 : Complex.exp (-(Complex.I * (θ : ℂ))) *
        Complex.exp ((((2 * n + 1 : ℕ) * θ : ℝ) : ℂ) * Complex.I) = w ^ n := by
      rw [← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have h2 : Complex.exp (-(Complex.I * (θ : ℂ))) *
        Complex.exp (-((((2 * n + 1 : ℕ) * θ : ℝ) : ℂ) * Complex.I)) = w⁻¹ ^ (n + 1) := by
      rw [← Complex.exp_add, ← Complex.exp_neg, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    calc htCoeff K eps n * w ^ n + htCoeff K eps n * w⁻¹ ^ (n + 1)
        = htCoeff K eps n * (w ^ n + w⁻¹ ^ (n + 1)) := by ring
      _ = htCoeff K eps n * (Complex.exp (-(Complex.I * (θ : ℂ))) *
            (Complex.exp ((((2 * n + 1 : ℕ) * θ : ℝ) : ℂ) * Complex.I) +
             Complex.exp (-((((2 * n + 1 : ℕ) * θ : ℝ) : ℂ) * Complex.I)))) := by
          rw [← h1, ← h2]; ring
      _ = htCoeff K eps n * (Complex.exp (-(Complex.I * (θ : ℂ))) *
            ((2 : ℂ) * (Real.cos ((2 * n + 1 : ℕ) * θ) : ℂ))) := by rw [← hcos]
      _ = Complex.exp (-(Complex.I * (θ : ℂ))) * 2 *
            (htCoeff K eps n * (Real.cos ((2 * n + 1 : ℕ) * θ) : ℂ)) := by ring
  rw [hpair, norm_mul]
  have hunit : ‖Complex.exp (-(Complex.I * (θ : ℂ)))‖ = 1 := by
    have : -(Complex.I * (θ : ℂ)) = (((-θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [this]; exact Complex.norm_exp_ofReal_mul_I (-θ)
  rw [hunit, one_mul]

/-- Every point on the unit circle has `‖h(w)‖ ≤ M₁` given `∀ θ, ‖P(θ)‖ ≤ M₁`. -/
lemma norm_htLaurent_le_on_unit_circle {K : ℝ} (hK : 1 < K) {eps : ℂ} (heps : ‖eps‖ = 1)
    {M₁ : ℝ} (hM₁ : ∀ θ : ℝ, ‖htCosSeries K eps θ‖ ≤ M₁) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖htLaurent K eps w‖ ≤ M₁ := by
  let θ : ℝ := Complex.arg w / 2
  have hw_eq : w = Complex.exp (2 * Complex.I * (θ : ℂ)) := by
    have hre := Complex.norm_mul_exp_arg_mul_I w
    rw [hw, Complex.ofReal_one, one_mul] at hre
    rw [← hre]
    congr 1
    simp only [θ, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  rw [hw_eq, norm_htLaurent_unit_circle hK heps θ]
  exact hM₁ θ

/-- Every point on the outer circle `‖w‖ = K` has `‖h(w)‖ ≤ M₁`. -/
lemma norm_htLaurent_le_on_outer_circle {K : ℝ} (hK : 1 < K) {eps : ℂ} (heps : ‖eps‖ = 1)
    {M₁ : ℝ} (hM₁ : ∀ θ : ℝ, ‖htCosSeries K eps θ‖ ≤ M₁) {w : ℂ} (hw : ‖w‖ = K) :
    ‖htLaurent K eps w‖ ≤ M₁ := by
  have hK0 : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  let u : ℂ := w / (K : ℂ)
  have hu1 : ‖u‖ = 1 := by
    simp [u, hw, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ K),
      div_self (by linarith : K ≠ 0)]
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu1; norm_num at hu1
  have hw_eq : w = (K : ℂ) * u := by simp [u, mul_div_cancel₀ _ hK0]
  rw [hw_eq, htLaurent_scale hK heps hu0, norm_mul, norm_mul, heps, hu1, one_mul, one_mul]
  exact norm_htLaurent_le_on_unit_circle hK heps hM₁ (by rw [norm_mul, heps, hu1, one_mul])

/-! ### Elementary Zero-MeasureTheory Maximum Modulus Principle on the Annulus via Hadamard `h(w)^m` -/

/-- Bilateral `ℤ`-indexed coefficient extraction for `htLaurent`. -/
noncomputable def htBiCoeff (K : ℝ) (eps : ℂ) : ℤ → ℂ
  | Int.ofNat n => htCoeff K eps n
  | Int.negSucc n => htCoeff K eps n

/-- Splitting an absolutely convergent `ℤ`-indexed sum into `ℕ` nonnegative and negative halves. -/
lemma hasSum_int_of_nat {α : Type*} [NormedAddCommGroup α]
    {f : ℤ → α} {s₁ s₂ : α}
    (h₁ : HasSum (fun n : ℕ => f (n : ℤ)) s₁)
    (h₂ : HasSum (fun n : ℕ => f (Int.negSucc n)) s₂) :
    HasSum f (s₁ + s₂) := by
  let f₁ : ℤ → α := fun k => match k with | Int.ofNat n => f (n : ℤ) | Int.negSucc _ => 0
  let f₂ : ℤ → α := fun k => match k with | Int.ofNat _ => 0 | Int.negSucc n => f (Int.negSucc n)
  have hf₁ : HasSum f₁ s₁ :=
    (Function.Injective.hasSum_iff (f := f₁) (g := Int.ofNat) (fun _ _ h => Int.ofNat_inj.mp h) (fun k hk => by
      cases k with
      | ofNat n => exact absurd ⟨n, rfl⟩ hk
      | negSucc _ => rfl)).mp h₁
  have hf₂ : HasSum f₂ s₂ :=
    (Function.Injective.hasSum_iff (f := f₂) (g := Int.negSucc) (fun _ _ h => Int.negSucc_inj.mp h) (fun k hk => by
      cases k with
      | ofNat _ => rfl
      | negSucc n => exact absurd ⟨n, rfl⟩ hk)).mp h₂
  have hadd := hf₁.add hf₂
  refine hadd.congr_fun fun k => ?_
  cases k <;> simp [f₁, f₂]

lemma summable_int_iff_nat {α : Type*} [NormedAddCommGroup α] [CompleteSpace α]
    {f : ℤ → α} :
    Summable f ↔ Summable (fun n : ℕ => f (n : ℤ)) ∧ Summable (fun n : ℕ => f (Int.negSucc n)) := by
  constructor
  · intro h
    exact ⟨h.comp_injective (fun _ _ h' => Int.ofNat_inj.mp h'),
      h.comp_injective (fun _ _ h' => Int.negSucc_inj.mp h')⟩
  · rintro ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩
    exact ⟨s₁ + s₂, hasSum_int_of_nat hs₁ hs₂⟩

lemma tsum_int_eq_add_nat {α : Type*} [NormedAddCommGroup α] [CompleteSpace α]
    {f : ℤ → α} (hf : Summable f) :
    ∑' k : ℤ, f k = (∑' n : ℕ, f (n : ℤ)) + (∑' n : ℕ, f (Int.negSucc n)) :=
  (hasSum_int_of_nat (summable_int_iff_nat.mp hf).1.hasSum (summable_int_iff_nat.mp hf).2.hasSum).tsum_eq

/-- Discrete bilateral convolution on `ℤ`. -/
noncomputable def biConv (u v : ℤ → ℂ) (k : ℤ) : ℂ :=
  ∑' i : ℤ, u i * v (k - i)

lemma summable_biConv_and_eval {u v : ℤ → ℂ} {r : ℝ} (hr : 0 < r)
    (hu : Summable (fun i : ℤ => ‖u i‖ * r ^ i))
    (hv : Summable (fun j : ℤ => ‖v j‖ * r ^ j)) :
    Summable (fun k : ℤ => ‖biConv u v k‖ * r ^ k) ∧
      ∀ w : ℂ, ‖w‖ = r →
        (∑' i : ℤ, u i * w ^ i) * (∑' j : ℤ, v j * w ^ j) = ∑' k : ℤ, biConv u v k * w ^ k := by
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.1 + p.2, p.1)
      invFun := fun q => (q.2, q.1 - q.2)
      left_inv := fun ⟨a, b⟩ => by ext <;> simp
      right_inv := fun ⟨k, i⟩ => by ext <;> simp }
  have hprod_norm : Summable (fun p : ℤ × ℤ => (‖u p.1‖ * r ^ p.1) * (‖v p.2‖ * r ^ p.2)) :=
    hu.mul_of_nonneg hv (fun _ => by positivity) (fun _ => by positivity)
  have hreidx_norm : Summable (fun q : ℤ × ℤ => ‖u q.2 * v (q.1 - q.2)‖ * r ^ q.1) := by
    have h1 := (e.symm.summable_iff).mpr hprod_norm
    refine h1.congr fun ⟨k, i⟩ => ?_
    simp only [e, Equiv.coe_fn_symm_mk, norm_mul]
    have hzpow : r ^ i * r ^ (k - i) = r ^ k := by
      rw [← zpow_add₀ hr.ne', add_sub_cancel]
    calc ‖u i‖ * r ^ i * (‖v (k - i)‖ * r ^ (k - i))
        = ‖u i‖ * ‖v (k - i)‖ * (r ^ i * r ^ (k - i)) := by ring
      _ = ‖u i‖ * ‖v (k - i)‖ * r ^ k := by rw [hzpow]
  have hconv_bound : ∀ k : ℤ, ‖biConv u v k‖ * r ^ k ≤ ∑' i : ℤ, ‖u i * v (k - i)‖ * r ^ k := by
    intro k
    have hrow : Summable (fun i : ℤ => ‖u i * v (k - i)‖ * r ^ k) := hreidx_norm.prod_factor k
    have hrow0 : Summable (fun i : ℤ => ‖u i * v (k - i)‖) := by
      have hrk : r ^ k ≠ 0 := zpow_ne_zero k hr.ne'
      have := hrow.mul_right (r ^ k)⁻¹
      exact this.congr fun i => by simp [hrk]
    unfold biConv
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hrow0) (zpow_nonneg hr.le k)
  have hsum_rows : Summable (fun k : ℤ => ∑' i : ℤ, ‖u i * v (k - i)‖ * r ^ k) :=
    hreidx_norm.prod
  have hsum_conv : Summable (fun k : ℤ => ‖biConv u v k‖ * r ^ k) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hconv_bound hsum_rows
  refine ⟨hsum_conv, fun w hw => ?_⟩
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; linarith
  have hu_w : Summable (fun i : ℤ => u i * w ^ i) :=
    Summable.of_norm (by simpa [norm_mul, norm_zpow, hw] using hu)
  have hv_w : Summable (fun j : ℤ => v j * w ^ j) :=
    Summable.of_norm (by simpa [norm_mul, norm_zpow, hw] using hv)
  have hprod_w : Summable (fun p : ℤ × ℤ => (u p.1 * w ^ p.1) * (v p.2 * w ^ p.2)) := by
    refine Summable.of_norm ?_
    refine hprod_norm.congr fun p => ?_
    simp [norm_zpow, hw]
  have hreidx_w : Summable (fun q : ℤ × ℤ => (u q.2 * v (q.1 - q.2)) * w ^ q.1) := by
    have h1 := (e.symm.summable_iff).mpr hprod_w
    refine h1.congr fun ⟨k, i⟩ => ?_
    simp only [e, Equiv.coe_fn_symm_mk]
    have hzpow : w ^ i * w ^ (k - i) = w ^ k := by
      rw [← zpow_add₀ hw0, add_sub_cancel]
    calc u i * w ^ i * (v (k - i) * w ^ (k - i))
        = u i * v (k - i) * (w ^ i * w ^ (k - i)) := by ring
      _ = u i * v (k - i) * w ^ k := by rw [hzpow]
  calc (∑' i : ℤ, u i * w ^ i) * (∑' j : ℤ, v j * w ^ j)
      = ∑' p : ℤ × ℤ, (u p.1 * w ^ p.1) * (v p.2 * w ^ p.2) :=
          tsum_mul_tsum_of_summable_norm (by simpa [norm_mul, norm_zpow, hw] using hu)
            (by simpa [norm_mul, norm_zpow, hw] using hv)
    _ = ∑' q : ℤ × ℤ, (u q.2 * v (q.1 - q.2)) * w ^ q.1 := by
          rw [← e.symm.tsum_eq]
          refine tsum_congr fun ⟨k, i⟩ => ?_
          simp only [e, Equiv.coe_fn_symm_mk]
          have hzpow : w ^ i * w ^ (k - i) = w ^ k := by
            rw [← zpow_add₀ hw0, add_sub_cancel]
          calc u i * w ^ i * (v (k - i) * w ^ (k - i))
              = u i * v (k - i) * (w ^ i * w ^ (k - i)) := by ring
            _ = u i * v (k - i) * w ^ k := by rw [hzpow]
    _ = ∑' k : ℤ, ∑' i : ℤ, (u i * v (k - i)) * w ^ k :=
          hreidx_w.tsum_prod' (fun k => hreidx_w.prod_factor k)
    _ = ∑' k : ℤ, biConv u v k * w ^ k := by
          refine tsum_congr fun k => ?_
          unfold biConv
          rw [tsum_mul_right]

/-- Bilateral `ℤ`-Laurent Cauchy inequality via discrete `2N`-th roots of unity (zero MeasureTheory!). -/
lemma laurent_cauchy_bound {c : ℤ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hc : Summable (fun k : ℤ => ‖c k‖ * r ^ k))
    (hM : ∀ z : ℂ, ‖z‖ = r → ‖∑' j : ℤ, c j * z ^ j‖ ≤ M) (k : ℤ) :
    ‖c k‖ * r ^ k ≤ M := by
  have hpos_sum : Summable (fun n : ℕ => ‖c (n : ℤ)‖ * r ^ (n : ℤ)) :=
    (summable_int_iff_nat.mp hc).1
  have hneg_sum : Summable (fun n : ℕ => ‖c (Int.negSucc n)‖ * r ^ (Int.negSucc n)) :=
    (summable_int_iff_nat.mp hc).2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have htend1 := (Metric.tendsto_atTop.mp hpos_sum.hasSum.tendsto_sum_nat) (ε / 2) (by linarith)
  have htend2 := (Metric.tendsto_atTop.mp hneg_sum.hasSum.tendsto_sum_nat) (ε / 2) (by linarith)
  obtain ⟨N₁, hN₁⟩ := htend1
  obtain ⟨N₂, hN₂⟩ := htend2
  let N : ℕ := max (max N₁ N₂) (k.natAbs + 2)
  let P : ℕ := 2 * N + 2
  have hP_pos : 0 < P := by omega
  have htail1 : ∑' m : ℕ, ‖c ((m + N : ℕ) : ℤ)‖ * r ^ ((m + N : ℕ) : ℤ) < ε / 2 := by
    have hsplit := hpos_sum.sum_add_tsum_nat_add N
    have hdist := hN₁ N (le_trans (le_max_left _ _) (le_max_left _ _))
    rw [Real.dist_eq, abs_lt] at hdist; linarith
  have htail2 : ∑' m : ℕ, ‖c (Int.negSucc (m + N))‖ * r ^ (Int.negSucc (m + N)) < ε / 2 := by
    have hsplit := hneg_sum.sum_add_tsum_nat_add N
    have hdist := hN₂ N (le_trans (le_max_right _ _) (le_max_left _ _))
    rw [Real.dist_eq, abs_lt] at hdist; linarith
  let ω : ℕ → ℂ := fun t => Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / (P : ℂ))
  have hω_norm : ∀ t : ℕ, ‖ω t‖ = 1 := by
    intro t
    have : 2 * Real.pi * Complex.I * (t : ℂ) / (P : ℂ) =
        2 * Real.pi * Complex.I * (((t : ℝ) / (P : ℝ) : ℝ) : ℂ) := by push_cast; ring
    dsimp only [ω]; rw [this]; exact norm_exp_two_pi_I_mul_real _
  let ωk : ℕ → ℂ := fun t => Complex.exp (2 * Real.pi * Complex.I * (-k : ℂ) * (t : ℂ) / (P : ℂ))
  have hωk_norm : ∀ t : ℕ, ‖ωk t‖ = 1 := by
    intro t
    have : 2 * Real.pi * Complex.I * (-k : ℂ) * (t : ℂ) / (P : ℂ) =
        2 * Real.pi * Complex.I * ((((-k : ℤ) : ℝ) * (t : ℝ) / (P : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    dsimp only [ωk]; rw [this]; exact norm_exp_two_pi_I_mul_real _
  let S : ℂ := (P : ℂ)⁻¹ * ∑ t ∈ Finset.range P, (∑' j : ℤ, c j * ((r : ℂ) * ω t) ^ j) * ωk t
  have hS_le : ‖S‖ ≤ M := by
    have hterm : ∀ t ∈ Finset.range P, ‖(∑' j : ℤ, c j * ((r : ℂ) * ω t) ^ j) * ωk t‖ ≤ M := by
      intro t _
      rw [norm_mul, hωk_norm t, mul_one]
      apply hM
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, hω_norm t, mul_one]
    have hsum : ‖∑ t ∈ Finset.range P, (∑' j : ℤ, c j * ((r : ℂ) * ω t) ^ j) * ωk t‖ ≤ (P : ℝ) * M := by
      calc _ ≤ ∑ t ∈ Finset.range P, ‖(∑' j : ℤ, c j * ((r : ℂ) * ω t) ^ j) * ωk t‖ := norm_sum_le _ _
        _ ≤ ∑ _t ∈ Finset.range P, M := Finset.sum_le_sum hterm
        _ = (P : ℝ) * M := by simp
    dsimp only [S]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hPr : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP_pos
    calc (P : ℝ)⁻¹ * _ ≤ (P : ℝ)⁻¹ * ((P : ℝ) * M) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hPr.le)
      _ = M := inv_mul_cancel_left₀ hPr.ne' _
  let avg : ℤ → ℂ := fun j =>
    (P : ℂ)⁻¹ * ∑ t ∈ Finset.range P,
      Complex.exp (2 * Real.pi * Complex.I * ((j - k : ℤ) : ℂ) * (t : ℂ) / (P : ℂ))
  have havg_norm : ∀ j : ℤ, ‖avg j‖ ≤ 1 := by
    intro j
    dsimp only [avg]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hPr : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP_pos
    have hs1 : ‖∑ t ∈ Finset.range P,
        Complex.exp (2 * Real.pi * Complex.I * ((j - k : ℤ) : ℂ) * (t : ℂ) / (P : ℂ))‖ ≤ (P : ℝ) := by
      calc _ ≤ ∑ t ∈ Finset.range P,
            ‖Complex.exp (2 * Real.pi * Complex.I * ((j - k : ℤ) : ℂ) * (t : ℂ) / (P : ℂ))‖ :=
              norm_sum_le _ _
        _ = ∑ _t ∈ Finset.range P, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            have harg : 2 * Real.pi * Complex.I * ((j - k : ℤ) : ℂ) * (t : ℂ) / (P : ℂ) =
                2 * Real.pi * Complex.I * ((((j - k : ℤ) : ℝ) * (t : ℝ) / (P : ℝ) : ℝ) : ℂ) := by
              push_cast; ring
            rw [harg]; exact norm_exp_two_pi_I_mul_real _
        _ = (P : ℝ) := by simp
    calc (P : ℝ)⁻¹ * _ ≤ (P : ℝ)⁻¹ * (P : ℝ) := mul_le_mul_of_nonneg_left hs1 (inv_nonneg.mpr hPr.le)
      _ = 1 := inv_mul_cancel₀ hPr.ne'
  have hS_hasSum : HasSum (fun j : ℤ => c j * (r : ℂ) ^ j * avg j) S := by
    have heach : ∀ t ∈ Finset.range P,
        HasSum (fun j : ℤ => (P : ℂ)⁻¹ * (c j * ((r : ℂ) * ω t) ^ j * ωk t))
          ((P : ℂ)⁻¹ * ((∑' j : ℤ, c j * ((r : ℂ) * ω t) ^ j) * ωk t)) := by
      intro t _
      have hsj : Summable (fun j : ℤ => c j * ((r : ℂ) * ω t) ^ j) :=
        Summable.of_norm (by
          refine hc.congr fun j => ?_
          rw [norm_mul, norm_zpow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
            hω_norm t, mul_one])
      exact ((hsj.hasSum).mul_right (ωk t)).mul_left ((P : ℂ)⁻¹)
    have hfin := hasSum_sum heach
    have hS_eq : ∑ t ∈ Finset.range P, (P : ℂ)⁻¹ * ((∑' j : ℤ, c j * ((r : ℂ) * ω t) ^ j) * ωk t) = S := by
      rw [← Finset.mul_sum]
    rw [hS_eq] at hfin
    refine hfin.congr_fun fun j => ?_
    dsimp only [avg]
    rw [← Finset.mul_sum, mul_left_comm (c j * (r : ℂ) ^ j) ((P : ℂ)⁻¹), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [ω, ωk]
    rw [mul_zpow, ← Complex.exp_int_mul]
    have hexp : Complex.exp ((j : ℂ) * (2 * Real.pi * Complex.I * (t : ℂ) / (P : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * (-k : ℂ) * (t : ℂ) / (P : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((j - k : ℤ) : ℂ) * (t : ℂ) / (P : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    symm
    calc c j * ((r : ℂ) ^ j * Complex.exp ((j : ℂ) * (2 * Real.pi * Complex.I * (t : ℂ) / (P : ℂ)))) *
          Complex.exp (2 * Real.pi * Complex.I * (-k : ℂ) * (t : ℂ) / (P : ℂ))
        = c j * (r : ℂ) ^ j *
          (Complex.exp ((j : ℂ) * (2 * Real.pi * Complex.I * (t : ℂ) / (P : ℂ))) *
           Complex.exp (2 * Real.pi * Complex.I * (-k : ℂ) * (t : ℂ) / (P : ℂ))) := by ring
      _ = c j * (r : ℂ) ^ j *
          Complex.exp (2 * Real.pi * Complex.I * ((j - k : ℤ) : ℂ) * (t : ℂ) / (P : ℂ)) := by
          rw [hexp]
  have havg_small : ∀ j : ℤ, j.natAbs ≤ N → avg j = if j = k then 1 else 0 := by
    intro j hj
    dsimp only [avg]
    rw [sum_roots_of_unity P hP_pos (j - k)]
    have hdvd_iff : ((P : ℤ) ∣ j - k) ↔ j = k := by
      constructor
      · rintro ⟨q, hq⟩
        have hq0 : q = 0 := by
          by_contra hne
          have h1 : (P : ℤ) ≤ |(P : ℤ) * q| := by
            rw [abs_mul, abs_of_pos (Int.natCast_pos.mpr hP_pos)]
            have : 1 ≤ |q| := Int.one_le_abs hne
            nlinarith
          have h2 : |j - k| < (P : ℤ) := by
            have hj_le : |j| ≤ (N : ℤ) := by
              rw [Int.abs_eq_natAbs]; exact_mod_cast hj
            have hk_le : |k| < (N : ℤ) := by
              rw [Int.abs_eq_natAbs]; omega
            rw [abs_le] at hj_le
            rw [abs_lt] at hk_le ⊢
            omega
          rw [hq] at h2
          omega
        subst hq0; omega
      · rintro rfl; exact ⟨0, by simp⟩
    by_cases hjk : j = k
    · subst hjk
      have hPc : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hP_pos.ne'
      simp [hPc]
    · have hnd : ¬ ((P : ℤ) ∣ j - k) := fun h => hjk (hdvd_iff.mp h)
      simp [hjk, hnd]
  -- Split `S` into positive and negative `ℕ` parts, each split at `N`
  have hS_int : S = (∑' n : ℕ, c (n : ℤ) * (r : ℂ) ^ (n : ℤ) * avg (n : ℤ)) +
      (∑' n : ℕ, c (Int.negSucc n) * (r : ℂ) ^ (Int.negSucc n) * avg (Int.negSucc n)) := by
    rw [← hS_hasSum.tsum_eq, tsum_int_eq_add_nat hS_hasSum.summable]
  have hs_pos := (summable_int_iff_nat.mp hS_hasSum.summable).1
  have hs_neg := (summable_int_iff_nat.mp hS_hasSum.summable).2
  have hfin_pos_neg :
      (∑ n ∈ Finset.range N, c (n : ℤ) * (r : ℂ) ^ (n : ℤ) * avg (n : ℤ)) +
      (∑ n ∈ Finset.range N, c (Int.negSucc n) * (r : ℂ) ^ (Int.negSucc n) * avg (Int.negSucc n)) =
      c k * (r : ℂ) ^ k := by
    cases k with
    | ofNat m =>
      have hmN : m < N := by
        have : (Int.ofNat m).natAbs = m := rfl
        omega
      have h1 : ∑ n ∈ Finset.range N, c (n : ℤ) * (r : ℂ) ^ (n : ℤ) * avg (n : ℤ) =
          c (m : ℤ) * (r : ℂ) ^ (m : ℤ) := by
        have hcongr : ∀ n ∈ Finset.range N,
            c (n : ℤ) * (r : ℂ) ^ (n : ℤ) * avg (n : ℤ) =
            if n = m then c (m : ℤ) * (r : ℂ) ^ (m : ℤ) else 0 := by
          intro n hn
          have hnN : n < N := Finset.mem_range.mp hn
          rw [havg_small (n : ℤ) (by simp; omega)]
          by_cases hnm : n = m
          · subst hnm; simp
          · simp [hnm]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq' _ _]
        simp [Finset.mem_range.mpr hmN]
      have h2 : ∑ n ∈ Finset.range N,
          c (Int.negSucc n) * (r : ℂ) ^ (Int.negSucc n) * avg (Int.negSucc n) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        have hnN : n < N := Finset.mem_range.mp hn
        rw [havg_small (Int.negSucc n) (by change n + 1 ≤ N; omega)]
        simp
      rw [h1, h2, add_zero]
      rfl
    | negSucc m =>
      have hmN : m < N := by
        have : (Int.negSucc m).natAbs = m + 1 := rfl
        omega
      have h1 : ∑ n ∈ Finset.range N, c (n : ℤ) * (r : ℂ) ^ (n : ℤ) * avg (n : ℤ) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        have hnN : n < N := Finset.mem_range.mp hn
        rw [havg_small (n : ℤ) (by simp; omega)]
        simp
      have h2 : ∑ n ∈ Finset.range N,
          c (Int.negSucc n) * (r : ℂ) ^ (Int.negSucc n) * avg (Int.negSucc n) =
          c (Int.negSucc m) * (r : ℂ) ^ (Int.negSucc m) := by
        have hcongr : ∀ n ∈ Finset.range N,
            c (Int.negSucc n) * (r : ℂ) ^ (Int.negSucc n) * avg (Int.negSucc n) =
            if n = m then c (Int.negSucc m) * (r : ℂ) ^ (Int.negSucc m) else 0 := by
          intro n hn
          have hnN : n < N := Finset.mem_range.mp hn
          rw [havg_small (Int.negSucc n) (by change n + 1 ≤ N; omega)]
          by_cases hnm : n = m
          · subst hnm; simp
          · simp [hnm]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq' _ _]
        simp [Finset.mem_range.mpr hmN]
      rw [h1, zero_add, h2]
  have hS_split : S = c k * (r : ℂ) ^ k +
      (∑' m : ℕ, c ((m + N : ℕ) : ℤ) * (r : ℂ) ^ ((m + N : ℕ) : ℤ) * avg ((m + N : ℕ) : ℤ)) +
      (∑' m : ℕ, c (Int.negSucc (m + N)) * (r : ℂ) ^ (Int.negSucc (m + N)) * avg (Int.negSucc (m + N))) := by
    rw [hS_int, ← hs_pos.sum_add_tsum_nat_add N, ← hs_neg.sum_add_tsum_nat_add N, ← hfin_pos_neg]
    ring
  have ht1_norm : ‖∑' m : ℕ, c ((m + N : ℕ) : ℤ) * (r : ℂ) ^ ((m + N : ℕ) : ℤ) * avg ((m + N : ℕ) : ℤ)‖ ≤
      ∑' m : ℕ, ‖c ((m + N : ℕ) : ℤ)‖ * r ^ ((m + N : ℕ) : ℤ) := by
    have hsh := hpos_sum.comp_injective (add_left_injective N)
    have hle : ∀ m : ℕ, ‖c ((m + N : ℕ) : ℤ) * (r : ℂ) ^ ((m + N : ℕ) : ℤ) * avg ((m + N : ℕ) : ℤ)‖ ≤
        ‖c ((m + N : ℕ) : ℤ)‖ * r ^ ((m + N : ℕ) : ℤ) := by
      intro m
      rw [norm_mul, norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right (by positivity) (havg_norm _)
    have hsn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsh
    exact le_trans (norm_tsum_le_tsum_norm hsn) (hsn.tsum_le_tsum hle hsh)
  have ht2_norm : ‖∑' m : ℕ, c (Int.negSucc (m + N)) * (r : ℂ) ^ (Int.negSucc (m + N)) * avg (Int.negSucc (m + N))‖ ≤
      ∑' m : ℕ, ‖c (Int.negSucc (m + N))‖ * r ^ (Int.negSucc (m + N)) := by
    have hsh := hneg_sum.comp_injective (add_left_injective N)
    have hle : ∀ m : ℕ, ‖c (Int.negSucc (m + N)) * (r : ℂ) ^ (Int.negSucc (m + N)) * avg (Int.negSucc (m + N))‖ ≤
        ‖c (Int.negSucc (m + N))‖ * r ^ (Int.negSucc (m + N)) := by
      intro m
      rw [norm_mul, norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right (by positivity) (havg_norm _)
    have hsn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsh
    exact le_trans (norm_tsum_le_tsum_norm hsn) (hsn.tsum_le_tsum hle hsh)
  have hck_eq : c k * (r : ℂ) ^ k = S -
      ((∑' m : ℕ, c ((m + N : ℕ) : ℤ) * (r : ℂ) ^ ((m + N : ℕ) : ℤ) * avg ((m + N : ℕ) : ℤ)) +
       (∑' m : ℕ, c (Int.negSucc (m + N)) * (r : ℂ) ^ (Int.negSucc (m + N)) * avg (Int.negSucc (m + N)))) := by
    rw [hS_split]; ring
  have hnorm_ck : ‖c k‖ * r ^ k = ‖c k * (r : ℂ) ^ k‖ := by
    rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hr.le]
  calc ‖c k‖ * r ^ k
      = ‖S - ((∑' m : ℕ, c ((m + N : ℕ) : ℤ) * (r : ℂ) ^ ((m + N : ℕ) : ℤ) * avg ((m + N : ℕ) : ℤ)) +
              (∑' m : ℕ, c (Int.negSucc (m + N)) * (r : ℂ) ^ (Int.negSucc (m + N)) * avg (Int.negSucc (m + N))))‖ := by
          rw [hnorm_ck, hck_eq]
    _ ≤ ‖S‖ + ‖(∑' m : ℕ, c ((m + N : ℕ) : ℤ) * (r : ℂ) ^ ((m + N : ℕ) : ℤ) * avg ((m + N : ℕ) : ℤ)) +
              (∑' m : ℕ, c (Int.negSucc (m + N)) * (r : ℂ) ^ (Int.negSucc (m + N)) * avg (Int.negSucc (m + N)))‖ :=
          norm_sub_le _ _
    _ ≤ M + (‖∑' m : ℕ, c ((m + N : ℕ) : ℤ) * (r : ℂ) ^ ((m + N : ℕ) : ℤ) * avg ((m + N : ℕ) : ℤ)‖ +
             ‖∑' m : ℕ, c (Int.negSucc (m + N)) * (r : ℂ) ^ (Int.negSucc (m + N)) * avg (Int.negSucc (m + N))‖) :=
          add_le_add hS_le (norm_add_le _ _)
    _ ≤ M + ε := by linarith

/-- **Maximum modulus bound on the closed annulus `1 ≤ ‖w‖ ≤ K`** (elementary Hadamard `h(w)^m` proof,
ZERO MeasureTheory, ZERO `AbsMax`): if `∀ θ, ‖P(θ)‖ ≤ M₁`, then `‖h(w)‖ ≤ M₁` for `1 ≤ ‖w‖ ≤ K`. -/
lemma norm_htLaurent_le_on_annulus {K : ℝ} (hK : 1 < K) {eps : ℂ} (heps : ‖eps‖ = 1)
    {M₁ : ℝ} (hM₁_pos : 0 < M₁) (hM₁ : ∀ θ : ℝ, ‖htCosSeries K eps θ‖ ≤ M₁)
    {w : ℂ} (hw1 : 1 ≤ ‖w‖) (hwK : ‖w‖ ≤ K) :
    ‖htLaurent K eps w‖ ≤ M₁ := by
  by_cases h1 : ‖w‖ = 1
  · exact norm_htLaurent_le_on_unit_circle hK heps hM₁ h1
  by_cases h2 : ‖w‖ = K
  · exact norm_htLaurent_le_on_outer_circle hK heps hM₁ h2
  have hw_gt1 : 1 < ‖w‖ := lt_of_le_of_ne hw1 (Ne.symm h1)
  have hw_ltK : ‖w‖ < K := lt_of_le_of_ne hwK h2
  have hKpos : 0 < K := by linarith
  have hw_pos : 0 < ‖w‖ := by linarith
  -- Base bilateral representation of `htLaurent K eps`
  have hbase_sum : ∀ r : ℝ, 0 < r → Summable (fun k : ℤ => ‖htBiCoeff K eps k‖ * r ^ k) := by
    intro r hr
    rw [summable_int_iff_nat]
    constructor
    · simpa [htBiCoeff] using summable_htCoeff_mul_pow hK heps r hr.le
    · have h := summable_htCoeff_mul_pow hK heps r⁻¹ (inv_nonneg.mpr hr.le)
      have h' := h.mul_right r⁻¹
      refine h'.congr fun n => ?_
      simp only [htBiCoeff, zpow_negSucc, inv_pow, pow_succ]
      ring
  have hbase_eval : ∀ z : ℂ, z ≠ 0 →
      htLaurent K eps z = ∑' k : ℤ, htBiCoeff K eps k * z ^ k := by
    intro z hz
    have hsz : Summable (fun k : ℤ => htBiCoeff K eps k * z ^ k) :=
      Summable.of_norm (by
        have := hbase_sum ‖z‖ (norm_pos_iff.mpr hz)
        simpa [norm_mul, norm_zpow] using this)
    rw [tsum_int_eq_add_nat hsz]
    unfold htLaurent
    congr 1
    refine tsum_congr fun n => by simp [htBiCoeff, zpow_negSucc, inv_pow]
  -- By induction on `m ≥ 1`, `htLaurent K eps z ^ m` is an absolutely convergent bilateral Laurent series
  have hpow_laurent : ∀ m : ℕ, ∃ c : ℤ → ℂ,
      (∀ r : ℝ, 0 < r → Summable (fun k : ℤ => ‖c k‖ * r ^ k)) ∧
      (∀ z : ℂ, z ≠ 0 → htLaurent K eps z ^ (m + 1) = ∑' k : ℤ, c k * z ^ k) := by
    intro m
    induction m with
    | zero =>
      refine ⟨htBiCoeff K eps, hbase_sum, fun z hz => ?_⟩
      simpa [pow_one] using hbase_eval z hz
    | succ m ih =>
      obtain ⟨c, hc_sum, hc_eval⟩ := ih
      refine ⟨biConv c (htBiCoeff K eps), fun r hr => ?_, fun z hz => ?_⟩
      · exact (summable_biConv_and_eval hr (hc_sum r hr) (hbase_sum r hr)).1
      · have hmul := (summable_biConv_and_eval (norm_pos_iff.mpr hz)
          (hc_sum ‖z‖ (norm_pos_iff.mpr hz)) (hbase_sum ‖z‖ (norm_pos_iff.mpr hz))).2 z rfl
        rw [pow_succ, hc_eval z hz, hbase_eval z hz, hmul]
  -- For every `m ≥ 1`, `‖htLaurent K eps w‖ ^ (m + 1) ≤ C_w * M₁ ^ (m + 1)`
  let Cw : ℝ := 1 / (1 - ‖w‖ / K) + 1 / (‖w‖ - 1)
  have hCw_bound : ∀ m : ℕ, ‖htLaurent K eps w‖ ^ (m + 1) ≤ Cw * M₁ ^ (m + 1) := by
    intro m
    obtain ⟨c, hc_sum, hc_eval⟩ := hpow_laurent m
    have hbd1 : ∀ k : ℤ, ‖c k‖ * (1 : ℝ) ^ k ≤ M₁ ^ (m + 1) := fun k =>
      laurent_cauchy_bound (by norm_num) (hc_sum 1 (by norm_num))
        (fun z hz => by
          have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; norm_num at hz
          rw [← hc_eval z hz0, norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_htLaurent_le_on_unit_circle hK heps hM₁ hz) _)
        k
    have hbdK : ∀ k : ℤ, ‖c k‖ * K ^ k ≤ M₁ ^ (m + 1) := fun k =>
      laurent_cauchy_bound hKpos (hc_sum K hKpos)
        (fun z hz => by
          have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith
          rw [← hc_eval z hz0, norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_htLaurent_le_on_outer_circle hK heps hM₁ hz) _)
        k
    have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw_gt1; linarith
    have hsw : Summable (fun k : ℤ => ‖c k * w ^ k‖) := by
      simpa [norm_mul, norm_zpow] using hc_sum ‖w‖ hw_pos
    have hnorm_le : ‖htLaurent K eps w‖ ^ (m + 1) ≤
        (∑' n : ℕ, ‖c (n : ℤ)‖ * ‖w‖ ^ n) + (∑' n : ℕ, ‖c (Int.negSucc n)‖ * ‖w‖⁻¹ ^ (n + 1)) := by
      rw [← norm_pow, hc_eval w hw0]
      calc ‖∑' k : ℤ, c k * w ^ k‖
          ≤ ∑' k : ℤ, ‖c k * w ^ k‖ := norm_tsum_le_tsum_norm hsw
        _ = (∑' n : ℕ, ‖c (n : ℤ) * w ^ (n : ℤ)‖) + (∑' n : ℕ, ‖c (Int.negSucc n) * w ^ (Int.negSucc n)‖) :=
            tsum_int_eq_add_nat hsw
        _ = (∑' n : ℕ, ‖c (n : ℤ)‖ * ‖w‖ ^ n) + (∑' n : ℕ, ‖c (Int.negSucc n)‖ * ‖w‖⁻¹ ^ (n + 1)) := by
            congr 1
            · refine tsum_congr fun n => by simp [norm_pow]
            · refine tsum_congr fun n => by simp [zpow_negSucc, norm_inv, norm_pow]
    have hpos_part : ∑' n : ℕ, ‖c (n : ℤ)‖ * ‖w‖ ^ n ≤ M₁ ^ (m + 1) * (1 / (1 - ‖w‖ / K)) := by
      have hq_nonneg : 0 ≤ ‖w‖ / K := by positivity
      have hq_lt : ‖w‖ / K < 1 := (div_lt_one hKpos).mpr hw_ltK
      have hgeom : Summable (fun n : ℕ => M₁ ^ (m + 1) * (‖w‖ / K) ^ n) :=
        (summable_geometric_of_lt_one hq_nonneg hq_lt).mul_left _
      have hterm : ∀ n : ℕ, ‖c (n : ℤ)‖ * ‖w‖ ^ n ≤ M₁ ^ (m + 1) * (‖w‖ / K) ^ n := by
        intro n
        have hck := hbdK (n : ℤ)
        rw [zpow_natCast] at hck
        have hKpn : 0 < K ^ n := pow_pos hKpos n
        rw [div_pow, mul_div_assoc', le_div_iff₀ hKpn]
        calc ‖c (n : ℤ)‖ * ‖w‖ ^ n * K ^ n
            = (‖c (n : ℤ)‖ * K ^ n) * ‖w‖ ^ n := by ring
          _ ≤ M₁ ^ (m + 1) * ‖w‖ ^ n := mul_le_mul_of_nonneg_right hck (by positivity)
      have hs_lhs : Summable (fun n : ℕ => ‖c (n : ℤ)‖ * ‖w‖ ^ n) :=
        Summable.of_nonneg_of_le (fun _ => by positivity) hterm hgeom
      calc ∑' n : ℕ, ‖c (n : ℤ)‖ * ‖w‖ ^ n
          ≤ ∑' n : ℕ, M₁ ^ (m + 1) * (‖w‖ / K) ^ n := hs_lhs.tsum_le_tsum hterm hgeom
        _ = M₁ ^ (m + 1) * (1 - ‖w‖ / K)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nonneg hq_lt]
        _ = M₁ ^ (m + 1) * (1 / (1 - ‖w‖ / K)) := by rw [one_div]
    have hneg_part : ∑' n : ℕ, ‖c (Int.negSucc n)‖ * ‖w‖⁻¹ ^ (n + 1) ≤ M₁ ^ (m + 1) * (1 / (‖w‖ - 1)) := by
      have hinv_nonneg : 0 ≤ ‖w‖⁻¹ := inv_nonneg.mpr hw_pos.le
      have hinv_lt : ‖w‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hw_gt1
      have hgeom : Summable (fun n : ℕ => M₁ ^ (m + 1) * ‖w‖⁻¹ ^ (n + 1)) := by
        have h := (summable_geometric_of_lt_one hinv_nonneg hinv_lt).mul_right ‖w‖⁻¹
        simpa [pow_succ, mul_assoc] using h.mul_left (M₁ ^ (m + 1))
      have hterm : ∀ n : ℕ, ‖c (Int.negSucc n)‖ * ‖w‖⁻¹ ^ (n + 1) ≤ M₁ ^ (m + 1) * ‖w‖⁻¹ ^ (n + 1) := by
        intro n
        have hc1 := hbd1 (Int.negSucc n)
        rw [one_zpow, mul_one] at hc1
        exact mul_le_mul_of_nonneg_right hc1 (by positivity)
      have hs_lhs : Summable (fun n : ℕ => ‖c (Int.negSucc n)‖ * ‖w‖⁻¹ ^ (n + 1)) :=
        Summable.of_nonneg_of_le (fun _ => by positivity) hterm hgeom
      have hgeom_val : ∑' n : ℕ, ‖w‖⁻¹ ^ (n + 1) = 1 / (‖w‖ - 1) := by
        simp_rw [pow_succ']
        rw [tsum_mul_left, tsum_geometric_of_lt_one hinv_nonneg hinv_lt]
        have hne : ‖w‖ - 1 ≠ 0 := by linarith
        field_simp [hw_pos.ne', hne]
      calc ∑' n : ℕ, ‖c (Int.negSucc n)‖ * ‖w‖⁻¹ ^ (n + 1)
          ≤ ∑' n : ℕ, M₁ ^ (m + 1) * ‖w‖⁻¹ ^ (n + 1) := hs_lhs.tsum_le_tsum hterm hgeom
        _ = M₁ ^ (m + 1) * (1 / (‖w‖ - 1)) := by rw [tsum_mul_left, hgeom_val]
    have hsum_parts : M₁ ^ (m + 1) * (1 / (1 - ‖w‖ / K)) + M₁ ^ (m + 1) * (1 / (‖w‖ - 1)) =
        Cw * M₁ ^ (m + 1) := by
      dsimp only [Cw]; ring
    linarith
  -- If `M₁ < ‖htLaurent K eps w‖`, then `(‖h w‖ / M₁)^(m+1) ≤ Cw` for all `m`, contradiction!
  by_contra hlt
  push Not at hlt
  have hratio_gt1 : 1 < ‖htLaurent K eps w‖ / M₁ := (one_lt_div hM₁_pos).mpr hlt
  have htend : Filter.Tendsto (fun m : ℕ => (‖htLaurent K eps w‖ / M₁) ^ m)
      Filter.atTop Filter.atTop := tendsto_pow_atTop_atTop_of_one_lt hratio_gt1
  obtain ⟨m, hm⟩ := (Filter.tendsto_atTop.mp htend (Cw + 1)).exists
  have hm1 : Cw + 1 ≤ (‖htLaurent K eps w‖ / M₁) ^ (m + 1) := by
    have h1 : (‖htLaurent K eps w‖ / M₁) ^ m ≤ (‖htLaurent K eps w‖ / M₁) ^ (m + 1) := by
      rw [pow_succ]
      have hp : 0 ≤ (‖htLaurent K eps w‖ / M₁) ^ m := by positivity
      nlinarith
    linarith
  have hbd := hCw_bound m
  have hdiv : (‖htLaurent K eps w‖ / M₁) ^ (m + 1) ≤ Cw := by
    rw [div_pow, div_le_iff₀ (pow_pos hM₁_pos _)]
    exact hbd
  linarith

/-- Exact maximum term: for `r = K^m * s` with `1 ≤ s ≤ K`, the `m`-th term maximizes `‖a_n‖ r^n`. -/
lemma maxTerm_htCoeff_ge {K : ℝ} (hK : 1 < K) {eps : ℂ} (heps : ‖eps‖ = 1)
    {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    ‖htCoeff K eps m‖ * r ^ m ≤ maxTerm (htCoeff K eps) r := by
  have hsum := summable_htCoeff_mul_pow hK heps r hr
  have hbdd : BddAbove {x : ℝ | ∃ n : ℕ, x = ‖htCoeff K eps n‖ * r ^ n} := by
    obtain ⟨C, hC⟩ := hsum.tendsto_atTop_zero.bddAbove_range
    refine ⟨C, ?_⟩
    rintro x ⟨n, rfl⟩
    exact hC ⟨n, rfl⟩
  exact le_csSup hbdd ⟨m, rfl⟩

/-- Bound on the negative-index tail `‖∑_{n≥0} a_n z^{-(n+1)}‖ ≤ 1 / (‖z‖ - 1)` for `1 < ‖z‖`. -/
lemma norm_neg_tail_le {K : ℝ} (hK : 1 < K) {eps : ℂ} (heps : ‖eps‖ = 1)
    {z : ℂ} (hz : 1 < ‖z‖) :
    ‖∑' n : ℕ, htCoeff K eps n * z⁻¹ ^ (n + 1)‖ ≤ 1 / (‖z‖ - 1) := by
  have hpos : 0 < ‖z‖ := by linarith
  have hinv_nonneg : 0 ≤ ‖z‖⁻¹ := inv_nonneg.mpr hpos.le
  have hinv_lt : ‖z‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz
  have hgeom : Summable (fun n : ℕ => ‖z‖⁻¹ ^ (n + 1)) := by
    simpa [pow_succ] using (summable_geometric_of_lt_one hinv_nonneg hinv_lt).mul_right ‖z‖⁻¹
  have hterm : ∀ n : ℕ, ‖htCoeff K eps n * z⁻¹ ^ (n + 1)‖ ≤ ‖z‖⁻¹ ^ (n + 1) := by
    intro n
    rw [norm_mul, norm_pow, norm_inv, norm_htCoeff hK heps n]
    have hKinv : K⁻¹ ^ tri n ≤ 1 := pow_le_one₀ (inv_nonneg.mpr (by linarith)) (inv_le_one_of_one_le₀ hK.le)
    calc K⁻¹ ^ tri n * ‖z‖⁻¹ ^ (n + 1)
        ≤ 1 * ‖z‖⁻¹ ^ (n + 1) := mul_le_mul_of_nonneg_right hKinv (by positivity)
      _ = ‖z‖⁻¹ ^ (n + 1) := one_mul _
  have hsum_norm : Summable (fun n : ℕ => ‖htCoeff K eps n * z⁻¹ ^ (n + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeom
  have hgeom_val : ∑' n : ℕ, ‖z‖⁻¹ ^ (n + 1) = 1 / (‖z‖ - 1) := by
    simp_rw [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_lt_one hinv_nonneg hinv_lt]
    have hne : ‖z‖ - 1 ≠ 0 := by linarith
    field_simp [hpos.ne', hne]
  calc ‖∑' n : ℕ, htCoeff K eps n * z⁻¹ ^ (n + 1)‖
      ≤ ∑' n : ℕ, ‖htCoeff K eps n * z⁻¹ ^ (n + 1)‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, ‖z‖⁻¹ ^ (n + 1) := hsum_norm.tsum_le_tsum hterm hgeom
    _ = 1 / (‖z‖ - 1) := hgeom_val

/-- **He–Tang Theorem 2.8 (unconditional)**: for any `K > 1`, unimodular `ε`, and `M₁ > 0`
satisfying `∀ θ, ‖P(θ)‖ ≤ M₁`, we have `1 / M₁ ≤ β(f_{K, ε})`. -/
theorem he_tang_lower_bound {K : ℝ} (hK : 1 < K) {eps : ℂ} (heps : ‖eps‖ = 1)
    {M₁ : ℝ} (hM₁_pos : 0 < M₁) (hM₁ : ∀ θ : ℝ, ‖htCosSeries K eps θ‖ ≤ M₁) :
    1 / M₁ ≤ erdosBeta (htCoeff K eps) (htEntire K eps) := by
  unfold erdosBeta
  have hKpos : 0 < K := by linarith
  have hlogK : 0 < Real.log K := Real.log_pos hK
  have hev : ∀ δ > 0, ∀ᶠ r : ℝ in Filter.atTop,
      1 / (M₁ + δ) ≤ maxTerm (htCoeff K eps) r / maxModulus (htEntire K eps) r := by
    intro δ hδ
    refine Filter.eventually_atTop.mpr ⟨max K (1 + 1 / δ), fun r hr => ?_⟩
    have hrK : K ≤ r := le_trans (le_max_left _ _) hr
    have hr1 : 1 + 1 / δ ≤ r := le_trans (le_max_right _ _) hr
    have hr_gt1 : 1 < r := by linarith
    have hr_pos : 0 < r := by linarith
    let m : ℕ := Nat.floor (Real.log r / Real.log K)
    have hlogr_nonneg : 0 ≤ Real.log r / Real.log K :=
      div_nonneg (Real.log_nonneg hr_gt1.le) hlogK.le
    have hm_le : (m : ℝ) ≤ Real.log r / Real.log K := Nat.floor_le hlogr_nonneg
    have hlt_m1 : Real.log r / Real.log K < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hKm_le : K ^ m ≤ r := by
      have h1 : (m : ℝ) * Real.log K ≤ Real.log r := (le_div_iff₀ hlogK).mp hm_le
      rw [← Real.log_pow] at h1
      exact (Real.log_le_log_iff (pow_pos hKpos m) hr_pos).mp h1
    have hr_le_Km1 : r ≤ K ^ (m + 1) := by
      have h1 : Real.log r ≤ ((m : ℝ) + 1) * Real.log K := ((div_lt_iff₀ hlogK).mp hlt_m1).le
      have h2 : ((m : ℝ) + 1) * Real.log K = Real.log (K ^ (m + 1)) := by
        rw [Real.log_pow]; push_cast; ring
      rw [h2] at h1
      exact (Real.log_le_log_iff hr_pos (pow_pos hKpos (m + 1))).mp h1
    have hKm_pos : 0 < K ^ m := pow_pos hKpos m
    have hm_ge1 : 1 ≤ ‖htCoeff K eps m‖ * r ^ m := by
      rw [norm_htCoeff hK heps m]
      have htri_le : tri m ≤ m * m := by
        unfold tri
        have : m * (m + 1) ≤ 2 * (m * m) + 1 := by
          cases m with
          | zero => simp
          | succ k => nlinarith
        omega
      have hr_pow : (K ^ m) ^ m ≤ r ^ m := pow_le_pow_left₀ hKm_pos.le hKm_le m
      have hKm2 : (K ^ m) ^ m = K ^ (m * m) := (pow_mul K m m).symm
      have h1 : 1 ≤ K⁻¹ ^ tri m * K ^ (m * m) := by
        rw [inv_pow, inv_mul_eq_div, one_le_div (pow_pos hKpos _)]
        exact pow_le_pow_right₀ hK.le htri_le
      calc (1 : ℝ) ≤ K⁻¹ ^ tri m * K ^ (m * m) := h1
        _ = K⁻¹ ^ tri m * (K ^ m) ^ m := by rw [hKm2]
        _ ≤ K⁻¹ ^ tri m * r ^ m := mul_le_mul_of_nonneg_left hr_pow (by positivity)
    have hf_le : ∀ z : ℂ, ‖z‖ = r → ‖htEntire K eps z‖ ≤ (‖htCoeff K eps m‖ * r ^ m) * (M₁ + δ) := by
      intro z hz
      have hK0 : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hKpos.ne'
      let w : ℂ := z / (K : ℂ) ^ m
      have hw_norm : ‖w‖ = r / K ^ m := by
        simp [w, hz, norm_pow, Complex.norm_real, Real.norm_of_nonneg hKpos.le]
      have hw1 : 1 ≤ ‖w‖ := by rw [hw_norm]; exact (one_le_div hKm_pos).mpr hKm_le
      have hwK : ‖w‖ ≤ K := by
        rw [hw_norm, div_le_iff₀ hKm_pos]
        simpa [pow_succ'] using hr_le_Km1
      have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw1; linarith
      have hz_eq : z = (K : ℂ) ^ m * w := by simp [w, mul_div_cancel₀ _ (pow_ne_zero m hK0)]
      have hh_eq : htEntire K eps z =
          htLaurent K eps z - ∑' n : ℕ, htCoeff K eps n * z⁻¹ ^ (n + 1) := by
        unfold htEntire htLaurent; ring
      have hh_bound : ‖htLaurent K eps z‖ ≤ ‖htCoeff K eps m‖ * r ^ m * M₁ := by
        rw [hz_eq, norm_htLaurent_pow_mul hK heps m w hw0]
        have hKm_w : K ^ m * ‖w‖ = r := by rw [hw_norm, mul_div_cancel₀ _ hKm_pos.ne']
        rw [hKm_w]
        have hew_norm : ‖eps ^ m * w‖ = ‖w‖ := by rw [norm_mul, norm_pow, heps, one_pow, one_mul]
        have hh_ann : ‖htLaurent K eps (eps ^ m * w)‖ ≤ M₁ :=
          norm_htLaurent_le_on_annulus hK heps hM₁_pos hM₁ (hew_norm ▸ hw1) (hew_norm ▸ hwK)
        exact mul_le_mul_of_nonneg_left hh_ann (by positivity)
      have htail : ‖∑' n : ℕ, htCoeff K eps n * z⁻¹ ^ (n + 1)‖ ≤ δ := by
        have h1 := norm_neg_tail_le hK heps (hz ▸ hr_gt1)
        rw [hz] at h1
        have h2 : 1 / (r - 1) ≤ δ := by
          rw [div_le_iff₀ (by linarith : 0 < r - 1)]
          have : 1 / δ ≤ r - 1 := by linarith
          exact (div_le_iff₀ hδ).mp this |> fun h => by linarith
        exact le_trans h1 h2
      calc ‖htEntire K eps z‖
          = ‖htLaurent K eps z - ∑' n : ℕ, htCoeff K eps n * z⁻¹ ^ (n + 1)‖ := by rw [hh_eq]
        _ ≤ ‖htLaurent K eps z‖ + ‖∑' n : ℕ, htCoeff K eps n * z⁻¹ ^ (n + 1)‖ := norm_sub_le _ _
        _ ≤ ‖htCoeff K eps m‖ * r ^ m * M₁ + δ := add_le_add hh_bound htail
        _ ≤ ‖htCoeff K eps m‖ * r ^ m * M₁ + (‖htCoeff K eps m‖ * r ^ m) * δ := by nlinarith
        _ = (‖htCoeff K eps m‖ * r ^ m) * (M₁ + δ) := by ring
    have hM_le : maxModulus (htEntire K eps) r ≤ (‖htCoeff K eps m‖ * r ^ m) * (M₁ + δ) := by
      apply csSup_le
      · exact ⟨‖htEntire K eps (r : ℂ)‖, (r : ℂ), by
          rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le], rfl⟩
      · rintro x ⟨z, hz, rfl⟩
        exact hf_le z hz
    have hmu_ge : ‖htCoeff K eps m‖ * r ^ m ≤ maxTerm (htCoeff K eps) r :=
      maxTerm_htCoeff_ge hK heps hr_pos.le m
    have hM_pos : 0 < maxModulus (htEntire K eps) r := by
      have h1 := norm_coeff_mul_pow_le_maxModulus (htEntire_isTranscendentalEntire hK heps).1 hr_pos m
      linarith
    rw [div_le_div_iff₀ (by linarith) hM_pos, one_mul]
    calc maxModulus (htEntire K eps) r
        ≤ (‖htCoeff K eps m‖ * r ^ m) * (M₁ + δ) := hM_le
      _ ≤ maxTerm (htCoeff K eps) r * (M₁ + δ) :=
          mul_le_mul_of_nonneg_right hmu_ge (by linarith)
  by_contra hlt
  push Not at hlt
  set L := Filter.liminf (fun r : ℝ => maxTerm (htCoeff K eps) r / maxModulus (htEntire K eps) r)
    Filter.atTop
  have h1 : L < 1 / M₁ := hlt
  let δ : ℝ := if L ≤ 0 then 1 else (1 / L - M₁) / 2
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hL0
    · norm_num
    · push Not at hL0
      have : M₁ < 1 / L := by
        rw [lt_div_iff₀ hL0]
        have := (lt_div_iff₀ hM₁_pos).mp h1
        linarith
      linarith
  have hL_lt : L < 1 / (M₁ + δ) := by
    dsimp only [δ]
    split_ifs with hL0
    · exact lt_of_le_of_lt hL0 (by positivity)
    · push Not at hL0
      have hM_lt : M₁ < 1 / L := by
        rw [lt_div_iff₀ hL0]
        have := (lt_div_iff₀ hM₁_pos).mp h1
        linarith
      rw [lt_div_iff₀ (by linarith)]
      have : L * (M₁ + (1 / L - M₁) / 2) = (L * M₁ + 1) / 2 := by field_simp [hL0.ne']; ring
      rw [this]
      have := (lt_div_iff₀ hM₁_pos).mp h1
      linarith
  have hbdd_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun r : ℝ => maxTerm (htCoeff K eps) r / maxModulus (htEntire K eps) r) :=
    ⟨1, Filter.eventually_map.mpr
      (Filter.eventually_atTop.mpr ⟨1, fun r hr =>
        ratio_le_one (htEntire_isTranscendentalEntire hK heps).1 (by linarith)⟩)⟩
  have hle_L : 1 / (M₁ + δ) ≤ L := Filter.le_liminf_of_le hbdd_above.isCoboundedUnder_ge (hev δ hδ_pos)
  linarith

end C51a
