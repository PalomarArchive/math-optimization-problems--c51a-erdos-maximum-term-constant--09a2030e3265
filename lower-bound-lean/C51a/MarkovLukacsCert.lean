module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.Cast.Order
public import C51a.ScalingTheorem

@[expose] public section

namespace C51a

/-! ### Exact Pythagorean-rational parameters `(K, ε)` -/

def K_rat : ℚ := 35681854422336827 / 10000000000000000
def t_rat : ℚ := (-230095711576306439) / 100000000000000000
def eps_re_rat : ℚ := (1 - t_rat ^ 2) / (1 + t_rat ^ 2)
def eps_im_rat : ℚ := (2 * t_rat) / (1 + t_rat ^ 2)
def q_re_rat : ℚ := eps_re_rat / K_rat
def q_im_rat : ℚ := eps_im_rat / K_rat

noncomputable def K_val : ℝ := (K_rat : ℝ)
noncomputable def eps_val : ℂ := ⟨(eps_re_rat : ℝ), (eps_im_rat : ℝ)⟩

lemma K_val_gt_one : 1 < K_val := by
  unfold K_val K_rat; norm_num

lemma K_val_ge_three : (3 : ℝ) ≤ K_val := by
  unfold K_val K_rat; norm_num

lemma eps_re_sq_add_im_sq : eps_re_rat ^ 2 + eps_im_rat ^ 2 = 1 := by
  unfold eps_re_rat eps_im_rat t_rat; norm_num

lemma norm_eps_val : ‖eps_val‖ = 1 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  have h : (eps_re_rat : ℝ) ^ 2 + (eps_im_rat : ℝ) ^ 2 = 1 := by
    exact_mod_cast eps_re_sq_add_im_sq
  simp [eps_val, h]

/-! ### Odd-cosine Chebyshev polynomials `R_n(cos² θ) * cos θ = cos((2n+1) θ)` -/

def R_eval : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 4 * x - 3
  | n + 2, x => (4 * x - 2) * R_eval (n + 1) x - R_eval n x

lemma cos_odd_mul_eq (n : ℕ) (θ : ℝ) :
    Real.cos ((2 * n + 1 : ℕ) * θ) = Real.cos θ * R_eval n ((Real.cos θ) ^ 2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [R_eval]
    | 1 =>
      simp only [R_eval, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have h3 : ((2 * 1 + 1 : ℝ) * θ) = 3 * θ := by ring
      rw [h3, Real.cos_three_mul]; ring
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      simp only [R_eval]
      have hsum : Real.cos ((2 * (k + 2) + 1 : ℕ) * θ) + Real.cos ((2 * k + 1 : ℕ) * θ) =
          2 * Real.cos (2 * θ) * Real.cos ((2 * (k + 1) + 1 : ℕ) * θ) := by
        have ha : ((2 * (k + 2) + 1 : ℕ) : ℝ) * θ = ((2 * (k + 1) + 1 : ℕ) : ℝ) * θ + 2 * θ := by
          push_cast; ring
        have hb : ((2 * k + 1 : ℕ) : ℝ) * θ = ((2 * (k + 1) + 1 : ℕ) : ℝ) * θ - 2 * θ := by
          push_cast; ring
        rw [ha, hb, Real.cos_add, Real.cos_sub]; ring
      have hcos2 : 2 * Real.cos (2 * θ) = 4 * (Real.cos θ) ^ 2 - 2 := by
        rw [Real.cos_two_mul]; ring
      rw [hcos2, h1, h0] at hsum; linarith

/-! ### Step-by-step exact small-integer coefficient verification (`N = 7`, `D = 2^76`) -/

def D_int : ℤ := 2 ^ 76
def D_rat : ℚ := (D_int : ℚ)

def u_table : List (ℤ × ℤ) := [
  (75557863725914323419136, 0),
  (-14447094933675589046808, -15481612167841764719208),
  (-409775525220576843253, 5920345274093455904187),
  (1291414957171718434995, -1048041865567830435180),
  (-461666998817584753783, -64216018678853900031),
  (75115668755564254235, 106872851432032471093),
  (7535427969341296773, -35825706926974647987),
  (-8781412162842387676, 5306089875096465751)
]

def c_table : List (ℤ × ℤ) := [
  (75557863725914323419136, 0),
  (-14447094933675589046808, -15481612167841764719208),
  (1291414957171718434995, -1048041865567830435180),
  (7535427969341296773, -35825706926974647987),
  (-76490286988294496, 212494777148598836),
  (-376605960061790, 103059454453810),
  (11306443622, 188845622998),
  (-14575828, -21153831)
]

def u_pair (k : ℕ) : ℤ × ℤ := u_table.getD k (0, 0)
def c_pair (n : ℕ) : ℤ × ℤ := c_table.getD n (0, 0)

def u_rat (k : ℕ) : ℚ × ℚ := ((u_pair k).1 / D_rat, (u_pair k).2 / D_rat)
def c_rat (n : ℕ) : ℚ × ℚ := ((c_pair n).1 / D_rat, (c_pair n).2 / D_rat)

noncomputable def u_cplx (k : ℕ) : ℂ := ⟨((u_rat k).1 : ℝ), ((u_rat k).2 : ℝ)⟩
noncomputable def c_cplx (n : ℕ) : ℂ := ⟨((c_rat n).1 : ℝ), ((c_rat n).2 : ℝ)⟩

def eu_cap_rat : ℚ := 1 / 10000000000000000000000
def ec_cap_rat : ℚ := 3 / 10000000000000000000000

lemma u_step_bound (k : ℕ) (hk : k < 7) :
    eu_cap_rat / 3 +
      |(u_rat k).1 * q_re_rat - (u_rat k).2 * q_im_rat - (u_rat (k + 1)).1| +
      |(u_rat k).1 * q_im_rat + (u_rat k).2 * q_re_rat - (u_rat (k + 1)).2| ≤ eu_cap_rat := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
    norm_num [u_rat, u_pair, u_table, q_re_rat, q_im_rat, eps_re_rat, eps_im_rat,
      t_rat, K_rat, D_rat, D_int, eu_cap_rat]
  | _ + 7 => omega

lemma c_step_bound (n : ℕ) (hn : n < 7) :
    ec_cap_rat / 3 + (|(c_rat n).1| + |(c_rat n).2|) * eu_cap_rat +
      |(c_rat n).1 * (u_rat (n + 1)).1 - (c_rat n).2 * (u_rat (n + 1)).2 - (c_rat (n + 1)).1| +
      |(c_rat n).1 * (u_rat (n + 1)).2 + (c_rat n).2 * (u_rat (n + 1)).1 - (c_rat (n + 1)).2| ≤
      ec_cap_rat := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
    norm_num [c_rat, c_pair, c_table, u_rat, u_pair, u_table, D_rat, D_int, eu_cap_rat, ec_cap_rat]
  | _ + 7 => omega

lemma norm_complex_mk_le (x y : ℝ) : ‖(⟨x, y⟩ : ℂ)‖ ≤ |x| + |y| := by
  have h : (⟨x, y⟩ : ℂ) = (x : ℂ) + (y : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [h]
  calc ‖(x : ℂ) + (y : ℂ) * Complex.I‖
      ≤ ‖(x : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |x| + |y| := by simp [Complex.norm_real]

lemma q_val_eq : eps_val / (K_val : ℂ) = ⟨(q_re_rat : ℝ), (q_im_rat : ℝ)⟩ := by
  apply Complex.ext
  · simp [eps_val, K_val, q_re_rat]
  · simp [eps_val, K_val, q_im_rat]

lemma norm_q_val_le : ‖eps_val / (K_val : ℂ)‖ ≤ 1 / 3 := by
  rw [norm_div, norm_eps_val, Complex.norm_real, Real.norm_of_nonneg (by linarith [K_val_gt_one])]
  have h3 := K_val_ge_three
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

lemma norm_u_err (k : ℕ) (hk : k < 8) :
    ‖(eps_val / (K_val : ℂ)) ^ k - u_cplx k‖ ≤ (eu_cap_rat : ℝ) := by
  induction k with
  | zero =>
    have h0 : u_cplx 0 = 1 := by
      apply Complex.ext <;> simp [u_cplx, u_rat, u_pair, u_table, D_rat, D_int]
    rw [pow_zero, h0, sub_self, norm_zero]
    unfold eu_cap_rat; norm_num
  | succ k ih =>
    have hstep_q := u_step_bound k (by omega)
    have hstep_r : (eu_cap_rat : ℝ) / 3 +
        (|((u_rat k).1 : ℝ) * (q_re_rat : ℝ) - ((u_rat k).2 : ℝ) * (q_im_rat : ℝ) -
          ((u_rat (k + 1)).1 : ℝ)| +
         |((u_rat k).1 : ℝ) * (q_im_rat : ℝ) + ((u_rat k).2 : ℝ) * (q_re_rat : ℝ) -
          ((u_rat (k + 1)).2 : ℝ)|) ≤ (eu_cap_rat : ℝ) := by
      have hcast : ((eu_cap_rat / 3 +
        |(u_rat k).1 * q_re_rat - (u_rat k).2 * q_im_rat - (u_rat (k + 1)).1| +
        |(u_rat k).1 * q_im_rat + (u_rat k).2 * q_re_rat - (u_rat (k + 1)).2| : ℚ) : ℝ) ≤
        (eu_cap_rat : ℝ) := by exact_mod_cast hstep_q
      push_cast at hcast; linarith
    let q : ℂ := eps_val / (K_val : ℂ)
    have hsplit : q ^ (k + 1) - u_cplx (k + 1) =
        (q ^ k - u_cplx k) * q + (u_cplx k * q - u_cplx (k + 1)) := by ring
    have hprod_diff : u_cplx k * q - u_cplx (k + 1) =
        ⟨((u_rat k).1 : ℝ) * (q_re_rat : ℝ) - ((u_rat k).2 : ℝ) * (q_im_rat : ℝ) -
          ((u_rat (k + 1)).1 : ℝ),
         ((u_rat k).1 : ℝ) * (q_im_rat : ℝ) + ((u_rat k).2 : ℝ) * (q_re_rat : ℝ) -
          ((u_rat (k + 1)).2 : ℝ)⟩ := by
      apply Complex.ext <;> simp [q, q_val_eq, u_cplx]
    have h1 : ‖(q ^ k - u_cplx k) * q‖ ≤ (eu_cap_rat : ℝ) / 3 := by
      rw [norm_mul]
      calc ‖q ^ k - u_cplx k‖ * ‖q‖
          ≤ (eu_cap_rat : ℝ) * (1 / 3) :=
            mul_le_mul (ih (by omega)) norm_q_val_le (norm_nonneg _) (by unfold eu_cap_rat; norm_num)
        _ = (eu_cap_rat : ℝ) / 3 := by ring
    have h2 : ‖u_cplx k * q - u_cplx (k + 1)‖ ≤
        |((u_rat k).1 : ℝ) * (q_re_rat : ℝ) - ((u_rat k).2 : ℝ) * (q_im_rat : ℝ) -
          ((u_rat (k + 1)).1 : ℝ)| +
        |((u_rat k).1 : ℝ) * (q_im_rat : ℝ) + ((u_rat k).2 : ℝ) * (q_re_rat : ℝ) -
          ((u_rat (k + 1)).2 : ℝ)| := by
      rw [hprod_diff]; exact norm_complex_mk_le _ _
    calc ‖q ^ (k + 1) - u_cplx (k + 1)‖
        = ‖(q ^ k - u_cplx k) * q + (u_cplx k * q - u_cplx (k + 1))‖ := by rw [hsplit]
      _ ≤ ‖(q ^ k - u_cplx k) * q‖ + ‖u_cplx k * q - u_cplx (k + 1)‖ := norm_add_le _ _
      _ ≤ (eu_cap_rat : ℝ) := by linarith

lemma norm_c_err (n : ℕ) (hn : n < 8) :
    ‖htCoeff K_val eps_val n - c_cplx n‖ ≤ (ec_cap_rat : ℝ) := by
  induction n with
  | zero =>
    have h0 : c_cplx 0 = 1 := by
      apply Complex.ext <;> simp [c_cplx, c_rat, c_pair, c_table, D_rat, D_int]
    rw [htCoeff, tri_zero, pow_zero, h0, sub_self, norm_zero]
    unfold ec_cap_rat; norm_num
  | succ n ih =>
    have hstep_q := c_step_bound n (by omega)
    have hstep_r : (ec_cap_rat : ℝ) / 3 +
        (|((c_rat n).1 : ℝ)| + |((c_rat n).2 : ℝ)|) * (eu_cap_rat : ℝ) +
        (|((c_rat n).1 : ℝ) * ((u_rat (n + 1)).1 : ℝ) -
          ((c_rat n).2 : ℝ) * ((u_rat (n + 1)).2 : ℝ) - ((c_rat (n + 1)).1 : ℝ)| +
         |((c_rat n).1 : ℝ) * ((u_rat (n + 1)).2 : ℝ) +
          ((c_rat n).2 : ℝ) * ((u_rat (n + 1)).1 : ℝ) - ((c_rat (n + 1)).2 : ℝ)|) ≤
        (ec_cap_rat : ℝ) := by
      have hcast : ((ec_cap_rat / 3 +
        (|(c_rat n).1| + |(c_rat n).2|) * eu_cap_rat +
        |(c_rat n).1 * (u_rat (n + 1)).1 - (c_rat n).2 * (u_rat (n + 1)).2 - (c_rat (n + 1)).1| +
        |(c_rat n).1 * (u_rat (n + 1)).2 + (c_rat n).2 * (u_rat (n + 1)).1 - (c_rat (n + 1)).2| : ℚ) : ℝ) ≤
        (ec_cap_rat : ℝ) := by exact_mod_cast hstep_q
      push_cast at hcast; linarith
    let q : ℂ := eps_val / (K_val : ℂ)
    have htri : htCoeff K_val eps_val (n + 1) = htCoeff K_val eps_val n * q ^ (n + 1) := by
      unfold htCoeff; rw [tri_succ, pow_add]
    have hsplit : htCoeff K_val eps_val (n + 1) - c_cplx (n + 1) =
        (htCoeff K_val eps_val n - c_cplx n) * q ^ (n + 1) +
        c_cplx n * (q ^ (n + 1) - u_cplx (n + 1)) +
        (c_cplx n * u_cplx (n + 1) - c_cplx (n + 1)) := by
      rw [htri]; ring
    have hq_pow : ‖q ^ (n + 1)‖ ≤ 1 / 3 := by
      rw [norm_pow]
      calc ‖q‖ ^ (n + 1) ≤ (1 / 3) ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg _) norm_q_val_le _
        _ ≤ (1 / 3) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 3 := pow_one _
    have h1 : ‖(htCoeff K_val eps_val n - c_cplx n) * q ^ (n + 1)‖ ≤ (ec_cap_rat : ℝ) / 3 := by
      rw [norm_mul]
      calc ‖htCoeff K_val eps_val n - c_cplx n‖ * ‖q ^ (n + 1)‖
          ≤ (ec_cap_rat : ℝ) * (1 / 3) :=
            mul_le_mul (ih (by omega)) hq_pow (norm_nonneg _) (by unfold ec_cap_rat; norm_num)
        _ = (ec_cap_rat : ℝ) / 3 := by ring
    have h2 : ‖c_cplx n * (q ^ (n + 1) - u_cplx (n + 1))‖ ≤
        (|((c_rat n).1 : ℝ)| + |((c_rat n).2 : ℝ)|) * (eu_cap_rat : ℝ) := by
      rw [norm_mul]
      exact mul_le_mul (norm_complex_mk_le _ _) (norm_u_err (n + 1) hn) (norm_nonneg _)
        (add_nonneg (abs_nonneg _) (abs_nonneg _))
    have hprod_diff : c_cplx n * u_cplx (n + 1) - c_cplx (n + 1) =
        ⟨((c_rat n).1 : ℝ) * ((u_rat (n + 1)).1 : ℝ) -
          ((c_rat n).2 : ℝ) * ((u_rat (n + 1)).2 : ℝ) - ((c_rat (n + 1)).1 : ℝ),
         ((c_rat n).1 : ℝ) * ((u_rat (n + 1)).2 : ℝ) +
          ((c_rat n).2 : ℝ) * ((u_rat (n + 1)).1 : ℝ) - ((c_rat (n + 1)).2 : ℝ)⟩ := by
      apply Complex.ext <;> simp [c_cplx, u_cplx]
    have h3 : ‖c_cplx n * u_cplx (n + 1) - c_cplx (n + 1)‖ ≤
        |((c_rat n).1 : ℝ) * ((u_rat (n + 1)).1 : ℝ) -
          ((c_rat n).2 : ℝ) * ((u_rat (n + 1)).2 : ℝ) - ((c_rat (n + 1)).1 : ℝ)| +
        |((c_rat n).1 : ℝ) * ((u_rat (n + 1)).2 : ℝ) +
          ((c_rat n).2 : ℝ) * ((u_rat (n + 1)).1 : ℝ) - ((c_rat (n + 1)).2 : ℝ)| := by
      rw [hprod_diff]; exact norm_complex_mk_le _ _
    calc ‖htCoeff K_val eps_val (n + 1) - c_cplx (n + 1)‖
        ≤ ‖(htCoeff K_val eps_val n - c_cplx n) * q ^ (n + 1) +
            c_cplx n * (q ^ (n + 1) - u_cplx (n + 1))‖ +
          ‖c_cplx n * u_cplx (n + 1) - c_cplx (n + 1)‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖(htCoeff K_val eps_val n - c_cplx n) * q ^ (n + 1)‖ +
          ‖c_cplx n * (q ^ (n + 1) - u_cplx (n + 1))‖ +
          ‖c_cplx n * u_cplx (n + 1) - c_cplx (n + 1)‖ := by
          linarith [norm_add_le ((htCoeff K_val eps_val n - c_cplx n) * q ^ (n + 1))
            (c_cplx n * (q ^ (n + 1) - u_cplx (n + 1)))]
      _ ≤ (ec_cap_rat : ℝ) := by linarith


/-! ### Rational Polynomial Nonnegativity Decomposition on `[0, 1]` (Two Weighted Squares + Nonnegative Monomials) -/

def Q_cap_num : ℤ := 292126696026785750750
def Q_cap_den : ℤ := 100000000000000000000

noncomputable def A_eval (x : ℝ) : ℝ :=
  (125302791047244162090856 : ℝ) +
    (-83185598934849938464212 : ℝ) * x +
    (19786091589757641059360 : ℝ) * x ^ 2 +
    (525265159656249654080 : ℝ) * x ^ 3 +
    (-18520801920109229056 : ℝ) * x ^ 4 +
    (-385796357789077504 : ℝ) * x ^ 5 +
    (47206731948032 : ℝ) * x ^ 6 +
    (-238810365952 : ℝ) * x ^ 7

noncomputable def B_eval (x : ℝ) : ℝ :=
  (41457318445970613321686 : ℝ) +
    (-42997327716850535399256 : ℝ) * x +
    (-12664519348737426245040 : ℝ) * x ^ 2 +
    (-2414953905584158816576 : ℝ) * x ^ 3 +
    (54111591406695762176 : ℝ) * x ^ 4 +
    (103017018890287104 : ℝ) * x ^ 5 +
    (774811363176448 : ℝ) * x ^ 6 +
    (-346584367104 : ℝ) * x ^ 7

noncomputable def Q_eval (x : ℝ) : ℝ :=
  (69677994787839788033069796610703398016466781328 : ℝ) * x +
    (-97647533031652716744332647613801346670572088704 : ℝ) * x ^ 2 +
    (50708180151817985302457521564504178336738735680 : ℝ) * x ^ 3 +
    (-9085421705688539602057247571328165891711269888 : ℝ) * x ^ 4 +
    (2688035330110637088429403047636423915259399168 : ℝ) * x ^ 5 +
    (321176917135051771507026851472674485558468608 : ℝ) * x ^ 6 +
    (16239221030871588965234772656427266493382656 : ℝ) * x ^ 7 +
    (-1195045440897063394804942648618315048681472 : ℝ) * x ^ 8 +
    (9402173340730283920907136179991356375040 : ℝ) * x ^ 9 +
    (86983994263100806020199643754098851840 : ℝ) * x ^ 10 +
    (971913470463171442989620839713865728 : ℝ) * x ^ 11 +
    (378202395293336878246160578379776 : ℝ) * x ^ 12 +
    (2861669144942454627624024014848 : ℝ) * x ^ 13 +
    (-2238487702907233703399784448 : ℝ) * x ^ 14 +
    (708604457628033592852480 : ℝ) * x ^ 15

lemma sum_c_re_R_eval (x : ℝ) :
    ∑ n ∈ Finset.range 8, ((c_pair n).1 : ℝ) * R_eval n x = A_eval x := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    c_pair, c_table, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, R_eval, A_eval]
  push_cast
  ring

lemma sum_c_im_R_eval (x : ℝ) :
    ∑ n ∈ Finset.range 8, ((c_pair n).2 : ℝ) * R_eval n x = B_eval x := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    c_pair, c_table, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, R_eval, B_eval]
  push_cast
  ring

lemma Q_eval_eq_four_x_sq (x : ℝ) :
    Q_eval x = 4 * x * (A_eval x ^ 2 + B_eval x ^ 2) := by
  unfold Q_eval A_eval B_eval
  ring

noncomputable def margin_poly_nonneg_F0 (x : ℝ) : ℝ :=
  ((-15674227034129537 : ℝ) / 10000000000000000) +
      ((22168633371840689 : ℝ) / 10000000000000000) * x +
      ((4303513206161927 : ℝ) / 10000000000000000) * x ^ 2 +
      ((-844980449408873 : ℝ) / 10000000000000000) * x ^ 3 +
      ((-16969354872891 : ℝ) / 10000000000000000) * x ^ 4 +
      ((485363354753 : ℝ) / 5000000000000000) * x ^ 5 +
      ((332235729 : ℝ) / 1000000000000000) * x ^ 6 +
      ((-11578277 : ℝ) / 1250000000000000) * x ^ 7

noncomputable def margin_poly_nonneg_F1 (x : ℝ) : ℝ :=
  ((6815079083132383 : ℝ) / 10000000000000000) +
      ((-17125021938895329 : ℝ) / 10000000000000000) * x +
      ((4851058434834739 : ℝ) / 5000000000000000) * x ^ 2 +
      ((648156889871119 : ℝ) / 10000000000000000) * x ^ 3 +
      ((-20028948406479 : ℝ) / 5000000000000000) * x ^ 4 +
      ((-286524962671 : ℝ) / 10000000000000000) * x ^ 5 +
      ((674742883 : ℝ) / 500000000000000) * x ^ 6 +
      ((11570159 : ℝ) / 5000000000000000) * x ^ 7

lemma margin_poly_nonneg (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ ((Q_cap_num : ℝ) / (Q_cap_den : ℝ) - Q_eval x / (D_int : ℝ) ^ 2) := by
  have h_sos : ((Q_cap_num : ℝ) / (Q_cap_den : ℝ) - Q_eval x / (D_int : ℝ) ^ 2) =
    ((24813601477302308561669779564115066169111 : ℝ) / 272225893536750770770699685945414569164800000000000000000) * x ^ 15 +
    (1 - x) * (
      (margin_poly_nonneg_F0 x) ^ 2 +
      (margin_poly_nonneg_F1 x) ^ 2 +
      ((3390934800453471 : ℝ) / 50000000000000000000000000000000) * (1 - x) ^ 14 +
      ((10243360118478052829511737511653246192265262283865143 : ℝ) / 8307674973655724205648794126752153600000000000000000000000000000000) * x ^ 1 * (1 - x) ^ 13 +
      ((7306727264766675030564366172969489973006028213275081 : ℝ) / 830767497365572420564879412675215360000000000000000000000000000000) * x ^ 2 * (1 - x) ^ 12 +
      ((303130330719976099103963519862307325878916143752305441 : ℝ) / 8307674973655724205648794126752153600000000000000000000000000000000) * x ^ 3 * (1 - x) ^ 11 +
      ((211510687482397019638846694172700493553181834991952581 : ℝ) / 2076918743413931051412198531688038400000000000000000000000000000000) * x ^ 4 * (1 - x) ^ 10 +
      ((1703195232225276230227901949598946977635530296775401751 : ℝ) / 8307674973655724205648794126752153600000000000000000000000000000000) * x ^ 5 * (1 - x) ^ 9 +
      ((256195754574442311285807335016040249674819351146554527 : ℝ) / 830767497365572420564879412675215360000000000000000000000000000000) * x ^ 6 * (1 - x) ^ 8 +
      ((2925432360130850942531285719331770882779534786707149753 : ℝ) / 8307674973655724205648794126752153600000000000000000000000000000000) * x ^ 7 * (1 - x) ^ 7 +
      ((63650655409905562667915146683036665726741961204165423 : ℝ) / 207691874341393105141219853168803840000000000000000000000000000000) * x ^ 8 * (1 - x) ^ 6 +
      ((1683242079648733957312478073878535758423422783686114077 : ℝ) / 8307674973655724205648794126752153600000000000000000000000000000000) * x ^ 9 * (1 - x) ^ 5 +
      ((418657491184920088334688586582844595480022358120013331 : ℝ) / 4153837486827862102824397063376076800000000000000000000000000000000) * x ^ 10 * (1 - x) ^ 4 +
      ((61469308076648261449158021065244812018526843141242879 : ℝ) / 1661534994731144841129758825350430720000000000000000000000000000000) * x ^ 11 * (1 - x) ^ 3 +
      ((19997439722760325811946059369297240673763583351173013 : ℝ) / 2076918743413931051412198531688038400000000000000000000000000000000) * x ^ 12 * (1 - x) ^ 2 +
      ((2709751365505761946474937931763795671730554890094289 : ℝ) / 1661534994731144841129758825350430720000000000000000000000000000000) * x ^ 13 * (1 - x) ^ 1 +
      ((23534367530395512275437000593911080970725696437837 : ℝ) / 166153499473114484112975882535043072000000000000000000000000000000) * x ^ 14
    ) := by
    unfold Q_eval Q_cap_num Q_cap_den D_int margin_poly_nonneg_F0 margin_poly_nonneg_F1; ring
  rw [h_sos]
  have h1x : 0 ≤ 1 - x := by linarith
  positivity

lemma norm_trunc_sq_le (θ : ℝ) :
    ‖(2 : ℂ) * ∑ n ∈ Finset.range 8, c_cplx n * (Real.cos ((2 * n + 1 : ℕ) * θ) : ℂ)‖ ^ 2 ≤
      (Q_cap_num : ℝ) / (Q_cap_den : ℝ) := by
  set x : ℝ := (Real.cos θ) ^ 2
  have hx0 : 0 ≤ x := sq_nonneg _
  have hx1 : x ≤ 1 := Real.cos_sq_le_one θ
  have hS_re : ((2 : ℂ) * ∑ n ∈ Finset.range 8, c_cplx n * (Real.cos ((2 * n + 1 : ℕ) * θ) : ℂ)).re =
      2 * Real.cos θ * (∑ n ∈ Finset.range 8, ((c_pair n).1 : ℝ) * R_eval n x) / (D_int : ℝ) := by
    rw [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.re_sum,
      Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [cos_odd_mul_eq n θ]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      c_cplx, c_rat, D_rat]
    push_cast; simp only [x]; ring
  have hS_im : ((2 : ℂ) * ∑ n ∈ Finset.range 8, c_cplx n * (Real.cos ((2 * n + 1 : ℕ) * θ) : ℂ)).im =
      2 * Real.cos θ * (∑ n ∈ Finset.range 8, ((c_pair n).2 : ℝ) * R_eval n x) / (D_int : ℝ) := by
    rw [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero, Complex.im_sum,
      Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [cos_odd_mul_eq n θ]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      c_cplx, c_rat, D_rat]
    push_cast; simp only [x]; ring
  have hnorm_sq : ‖(2 : ℂ) * ∑ n ∈ Finset.range 8, c_cplx n * (Real.cos ((2 * n + 1 : ℕ) * θ) : ℂ)‖ ^ 2 =
      Q_eval x / (D_int : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hS_re, hS_im,
      sum_c_re_R_eval, sum_c_im_R_eval, Q_eval_eq_four_x_sq]
    simp only [x]
    ring
  rw [hnorm_sq]
  have hmargin := margin_poly_nonneg x hx0 hx1
  linarith

lemma htCosSeries_tail_le :
    2 * ∑' k : ℕ, ‖htCoeff K_val eps_val (k + 8)‖ ≤ (26 : ℝ) / 1000000000000000000000 := by
  have hK : 1 < K_val := K_val_gt_one
  have hK9_pos : 0 ≤ (K_val⁻¹) ^ 9 := by positivity
  have hK9_lt : (K_val⁻¹) ^ 9 < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hK) (by norm_num)
  have hgeom : Summable (fun k : ℕ => (K_val⁻¹) ^ 36 * ((K_val⁻¹) ^ 9) ^ k) :=
    (summable_geometric_of_lt_one hK9_pos hK9_lt).mul_left _
  have hterm : ∀ k : ℕ, ‖htCoeff K_val eps_val (k + 8)‖ ≤ (K_val⁻¹) ^ 36 * ((K_val⁻¹) ^ 9) ^ k := by
    intro k
    rw [norm_htCoeff hK norm_eps_val (k + 8), ← pow_mul, ← pow_add]
    have htri : 36 + 9 * k ≤ tri (k + 8) := by
      unfold tri
      have hsq : k ≤ k * k := Nat.le_mul_self k
      have hprod : 2 * (36 + 9 * k) ≤ (k + 8) * (k + 8 + 1) := by nlinarith
      exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by linarith)
    exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hK.le) htri
  have hs_tail : Summable (fun k : ℕ => ‖htCoeff K_val eps_val (k + 8)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeom
  have hsum_le : ∑' k : ℕ, ‖htCoeff K_val eps_val (k + 8)‖ ≤
      (K_val⁻¹) ^ 36 / (1 - (K_val⁻¹) ^ 9) := by
    calc ∑' k : ℕ, ‖htCoeff K_val eps_val (k + 8)‖
        ≤ ∑' k : ℕ, (K_val⁻¹) ^ 36 * ((K_val⁻¹) ^ 9) ^ k := hs_tail.tsum_le_tsum hterm hgeom
      _ = (K_val⁻¹) ^ 36 * (1 - (K_val⁻¹) ^ 9)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hK9_pos hK9_lt]
      _ = (K_val⁻¹) ^ 36 / (1 - (K_val⁻¹) ^ 9) := by rw [div_eq_mul_inv]
  have hnum : 2 * ((K_val⁻¹) ^ 36 / (1 - (K_val⁻¹) ^ 9)) ≤ (26 : ℝ) / 1000000000000000000000 := by
    unfold K_val K_rat; norm_num
  linarith

/-- **Main certificate bound**: for all `θ : ℝ`,
`‖P_{K_val, eps_val}(θ)‖ ≤ 10^17 / 58507881967451358`. -/
theorem htCosSeries_bound (θ : ℝ) :
    ‖htCosSeries K_val eps_val θ‖ ≤ (100000000000000000 : ℝ) / 58507881967451358 := by
  have hK := K_val_gt_one
  have hs_norm : Summable (fun n : ℕ => ‖htCoeff K_val eps_val n * (Real.cos ((2 * n + 1 : ℕ) * θ) : ℂ)‖) := by
    have hs := summable_htCoeff_mul_pow hK norm_eps_val 1 (by norm_num)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hs
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, one_pow, mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  have hs : Summable (fun n : ℕ => htCoeff K_val eps_val n * (Real.cos ((2 * n + 1 : ℕ) * θ) : ℂ)) :=
    hs_norm.of_norm
  have hsplit : htCosSeries K_val eps_val θ =
      ((2 : ℂ) * ∑ n ∈ Finset.range 8, c_cplx n * (Real.cos ((2 * n + 1 : ℕ) * θ) : ℂ)) +
      ((2 : ℂ) * ∑ n ∈ Finset.range 8,
        (htCoeff K_val eps_val n - c_cplx n) * (Real.cos ((2 * n + 1 : ℕ) * θ) : ℂ)) +
      ((2 : ℂ) * ∑' k : ℕ, htCoeff K_val eps_val (k + 8) * (Real.cos ((2 * (k + 8) + 1 : ℕ) * θ) : ℂ)) := by
    unfold htCosSeries
    rw [← hs.sum_add_tsum_nat_add 8]
    have hfin : ∑ n ∈ Finset.range 8, htCoeff K_val eps_val n * (Real.cos ((2 * n + 1 : ℕ) * θ) : ℂ) =
        (∑ n ∈ Finset.range 8, c_cplx n * (Real.cos ((2 * n + 1 : ℕ) * θ) : ℂ)) +
        (∑ n ∈ Finset.range 8, (htCoeff K_val eps_val n - c_cplx n) *
          (Real.cos ((2 * n + 1 : ℕ) * θ) : ℂ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_; ring
    rw [hfin]; ring
  set M_poly : ℝ := (100000000000000000 : ℝ) / 58507881967451358 - (31 : ℝ) / 1000000000000000000000
  have hM_poly_nonneg : 0 ≤ M_poly := by unfold M_poly; norm_num
  have h1 : ‖(2 : ℂ) * ∑ n ∈ Finset.range 8, c_cplx n * (Real.cos ((2 * n + 1 : ℕ) * θ) : ℂ)‖ ≤ M_poly := by
    have hsq : ‖(2 : ℂ) * ∑ n ∈ Finset.range 8, c_cplx n * (Real.cos ((2 * n + 1 : ℕ) * θ) : ℂ)‖ ^ 2 ≤ M_poly ^ 2 := by
      have hcap : (Q_cap_num : ℝ) / (Q_cap_den : ℝ) ≤ M_poly ^ 2 := by
        unfold Q_cap_num Q_cap_den M_poly; norm_num
      exact le_trans (norm_trunc_sq_le θ) hcap
    nlinarith [norm_nonneg ((2 : ℂ) * ∑ n ∈ Finset.range 8,
      c_cplx n * (Real.cos ((2 * n + 1 : ℕ) * θ) : ℂ))]
  have h2 : ‖(2 : ℂ) * ∑ n ∈ Finset.range 8,
      (htCoeff K_val eps_val n - c_cplx n) * (Real.cos ((2 * n + 1 : ℕ) * θ) : ℂ)‖ ≤
      (5 : ℝ) / 1000000000000000000000 := by
    rw [norm_mul, Complex.norm_ofNat]
    have hs2 : ‖∑ n ∈ Finset.range 8,
        (htCoeff K_val eps_val n - c_cplx n) * (Real.cos ((2 * n + 1 : ℕ) * θ) : ℂ)‖ ≤
        ∑ n ∈ Finset.range 8, (ec_cap_rat : ℝ) := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n hn => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖htCoeff K_val eps_val n - c_cplx n‖ * |Real.cos ((2 * n + 1 : ℕ) * θ)|
          ≤ ‖htCoeff K_val eps_val n - c_cplx n‖ * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (norm_nonneg _)
        _ = ‖htCoeff K_val eps_val n - c_cplx n‖ := mul_one _
        _ ≤ (ec_cap_rat : ℝ) := norm_c_err n (Finset.mem_range.mp hn)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat] at hs2
    have hnum : (2 : ℝ) * ((8 : ℝ) * (ec_cap_rat : ℝ)) ≤ (5 : ℝ) / 1000000000000000000000 := by
      unfold ec_cap_rat; push_cast; norm_num
    linarith
  have h3 : ‖(2 : ℂ) * ∑' k : ℕ, htCoeff K_val eps_val (k + 8) *
      (Real.cos ((2 * (k + 8) + 1 : ℕ) * θ) : ℂ)‖ ≤ (26 : ℝ) / 1000000000000000000000 := by
    rw [norm_mul, Complex.norm_ofNat]
    have hsn_shift : Summable (fun k : ℕ =>
        ‖htCoeff K_val eps_val (k + 8) * (Real.cos ((2 * (k + 8) + 1 : ℕ) * θ) : ℂ)‖) :=
      hs_norm.comp_injective (add_left_injective 8)
    have hs_coeff_shift : Summable (fun k : ℕ => ‖htCoeff K_val eps_val (k + 8)‖) := by
      have h : Summable (fun n : ℕ => ‖htCoeff K_val eps_val n‖) := by
        simpa [one_pow, mul_one] using summable_htCoeff_mul_pow hK norm_eps_val 1 (by norm_num)
      exact h.comp_injective (add_left_injective 8)
    have hle : ‖∑' k : ℕ, htCoeff K_val eps_val (k + 8) *
        (Real.cos ((2 * (k + 8) + 1 : ℕ) * θ) : ℂ)‖ ≤
        ∑' k : ℕ, ‖htCoeff K_val eps_val (k + 8)‖ := by
      calc ‖∑' k : ℕ, htCoeff K_val eps_val (k + 8) * (Real.cos ((2 * (k + 8) + 1 : ℕ) * θ) : ℂ)‖
          ≤ ∑' k : ℕ, ‖htCoeff K_val eps_val (k + 8) * (Real.cos ((2 * (k + 8) + 1 : ℕ) * θ) : ℂ)‖ :=
            norm_tsum_le_tsum_norm hsn_shift
        _ ≤ ∑' k : ℕ, ‖htCoeff K_val eps_val (k + 8)‖ := by
            refine hsn_shift.tsum_le_tsum (fun k => ?_) hs_coeff_shift
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
    linarith [htCosSeries_tail_le]
  rw [hsplit]
  have htri1 := norm_add_le
    (((2 : ℂ) * ∑ n ∈ Finset.range 8, c_cplx n * (Real.cos ((2 * n + 1 : ℕ) * θ) : ℂ)) +
     ((2 : ℂ) * ∑ n ∈ Finset.range 8,
       (htCoeff K_val eps_val n - c_cplx n) * (Real.cos ((2 * n + 1 : ℕ) * θ) : ℂ)))
    ((2 : ℂ) * ∑' k : ℕ, htCoeff K_val eps_val (k + 8) * (Real.cos ((2 * (k + 8) + 1 : ℕ) * θ) : ℂ))
  have htri2 := norm_add_le
    ((2 : ℂ) * ∑ n ∈ Finset.range 8, c_cplx n * (Real.cos ((2 * n + 1 : ℕ) * θ) : ℂ))
    ((2 : ℂ) * ∑ n ∈ Finset.range 8,
      (htCoeff K_val eps_val n - c_cplx n) * (Real.cos ((2 * n + 1 : ℕ) * θ) : ℂ))
  unfold M_poly at h1
  linarith

end C51a
