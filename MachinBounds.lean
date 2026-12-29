import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.MeanValue

namespace Pi10000Cert

/-- 1. Machin-Identität direkt bewiesen über arctan-Additionstheorem -/
theorem pi_eq_machin :
    Real.pi = 16 * Real.arctan ((5 : ℝ)⁻¹) - 4 * Real.arctan ((239 : ℝ)⁻¹) := by
  have h1 : Real.arctan ((5 : ℝ)⁻¹) + Real.arctan ((5 : ℝ)⁻¹) = Real.arctan (5 / 12 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]
    norm_num
  have h2 : Real.arctan (5 / 12 : ℝ) + Real.arctan (5 / 12 : ℝ) = Real.arctan (120 / 119 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]
    norm_num
  have h4 : 4 * Real.arctan ((5 : ℝ)⁻¹) = Real.arctan (120 / 119 : ℝ) := by
    linarith
  have h_sub : Real.arctan (120 / 119 : ℝ) - Real.arctan ((239 : ℝ)⁻¹) = Real.arctan 1 := by
    rw [sub_eq_add_neg, ← Real.arctan_neg, Real.arctan_add (by norm_num)]
    norm_num
  rw [Real.arctan_one] at h_sub
  linarith

/-- Immer gültige untere Cast-Schranke für Nat-Subtraktion -/
lemma le_cast_sub_real (a b : ℕ) : (a : ℝ) - (b : ℝ) ≤ ((a - b : ℕ) : ℝ) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h]
  · have hlt : a < b := Nat.lt_of_not_le h
    rw [Nat.sub_eq_zero_of_le (le_of_lt hlt), Nat.cast_zero]
    have hR : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hlt
    linarith

/-- 2. Einzelnes ungerades Taylor-Glied scale / ((2k + 1) * x^(2k + 1)) in ℕ -/
def arctanTerm (x scale k : ℕ) : ℕ :=
  scale / ((2 * k + 1) * x ^ (2 * k + 1))

def arctanLowerLoop (x scale : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc =>
      let evenTerm := arctanTerm x scale (2 * i)
      let oddTerm  := arctanTerm x scale (2 * i + 1)
      arctanLowerLoop x scale i (acc + (evenTerm - (oddTerm + 1)))

def arctanLowerScaled (x scale m : ℕ) : ℕ :=
  arctanLowerLoop x scale m 0

def arctanUpperScaled (x scale m : ℕ) : ℕ :=
  arctanLowerScaled x scale m + arctanTerm x scale (2 * m) + (m + 1)

lemma term_bounds (x scale k : ℕ) (hx : 0 < x) :
    (arctanTerm x scale k : ℝ) ≤ (scale : ℝ) / ((2 * k + 1 : ℝ) * (x : ℝ) ^ (2 * k + 1)) ∧
    (scale : ℝ) / ((2 * k + 1 : ℝ) * (x : ℝ) ^ (2 * k + 1)) < (arctanTerm x scale k : ℝ) + 1 := by
  have h_den_nat : 0 < (2 * k + 1) * x ^ (2 * k + 1) := by positivity
  have h_den_pos : (0 : ℝ) < (2 * k + 1 : ℝ) * (x : ℝ) ^ (2 * k + 1) := by positivity
  constructor
  · have h_nat : arctanTerm x scale k * ((2 * k + 1) * x ^ (2 * k + 1)) ≤ scale :=
      Nat.div_mul_le_self scale _
    have h_real : (arctanTerm x scale k : ℝ) * ((2 * k + 1 : ℝ) * (x : ℝ) ^ (2 * k + 1)) ≤ (scale : ℝ) := by
      exact_mod_cast h_nat
    exact (le_div_iff₀ h_den_pos).mpr h_real
  · have h_nat : scale < ((2 * k + 1) * x ^ (2 * k + 1)) * (arctanTerm x scale k + 1) :=
      Nat.lt_mul_div_succ scale h_den_nat
    have h_comm : scale < (arctanTerm x scale k + 1) * ((2 * k + 1) * x ^ (2 * k + 1)) := by
      linarith
    have h_real : (scale : ℝ) < ((arctanTerm x scale k : ℝ) + 1) * ((2 * k + 1 : ℝ) * (x : ℝ) ^ (2 * k + 1)) := by
      exact_mod_cast h_comm
    exact (div_lt_iff₀ h_den_pos).mpr h_real

noncomputable def arctanPartialReal (x : ℕ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k / ((2 * k + 1 : ℝ) * (x : ℝ) ^ (2 * k + 1))

lemma geom_alt_sum (t : ℝ) (n : ℕ) :
    (1 + t ^ 2) * (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ (2 * k)) =
      1 - (-1 : ℝ) ^ n * t ^ (2 * n) := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have h1 : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by rw [pow_succ]; ring
      have h2 : t ^ (2 * (m + 1)) = t ^ (2 * m) * t ^ 2 := by rw [mul_add, pow_add]
      rw [h1, h2]
      ring


lemma hasDerivAt_arctan_rem (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => (-1 : ℝ) ^ n * (Real.arctan s -
      ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * s ^ (2 * k + 1) / (2 * k + 1 : ℝ)))
      (t ^ (2 * n) / (1 + t ^ 2)) t := by
  have h_sum : HasDerivAt
      (fun s => ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * s ^ (2 * k + 1) / (2 * k + 1 : ℝ))
      (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ (2 * k)) t := by
    have h_term : ∀ k ∈ Finset.range n,
        HasDerivAt (fun s : ℝ => (-1 : ℝ) ^ k * s ^ (2 * k + 1) / (2 * k + 1 : ℝ))
          ((-1 : ℝ) ^ k * t ^ (2 * k)) t := by
      intro k _
      have hk : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      have hd := ((hasDerivAt_pow (2 * k + 1) t).const_mul ((-1 : ℝ) ^ k)).div_const (2 * (k : ℝ) + 1)
      convert hd using 1
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      field_simp
    simpa only [Finset.sum_apply] using HasDerivAt.sum h_term
  have h_sub := (Real.hasDerivAt_arctan t).sub h_sum
  convert h_sub.const_mul ((-1 : ℝ) ^ n) using 1
  have h_pos : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  have h_geom := geom_alt_sum t n
  have h_sign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  field_simp
  calc (-1 : ℝ) ^ n * (1 - (1 + t ^ 2) * ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ (2 * k))
      = (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * t ^ (2 * n)) := by rw [h_geom]; ring
    _ = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * t ^ (2 * n) := by ring
    _ = t ^ (2 * n) := by rw [h_sign, one_mul]

lemma arctan_rem_nonneg (u : ℝ) (hu : 0 ≤ u) (n : ℕ) :
    0 ≤ (-1 : ℝ) ^ n * (Real.arctan u -
      ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * u ^ (2 * k + 1) / (2 * k + 1 : ℝ)) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp [zero_pow (Nat.succ_ne_zero _)]
  · let f : ℝ → ℝ := fun t => (-1 : ℝ) ^ n * (Real.arctan t -
      ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ (2 * k + 1) / (2 * k + 1 : ℝ))
    have hf0 : f 0 = 0 := by
      simp [f, zero_pow (Nat.succ_ne_zero _)]
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun t => t ^ (2 * n) / (1 + t ^ 2)) hu_pos
      (fun t _ => (hasDerivAt_arctan_rem n t).continuousAt.continuousWithinAt)
      (fun t _ => hasDerivAt_arctan_rem n t)
    rw [hf0, sub_zero] at hc
    have h_slope_nonneg : 0 ≤ f u / u := by
      rw [← hc]
      positivity
    exact (div_nonneg_iff.mp h_slope_nonneg).resolve_right (by linarith) |>.1

lemma arctan_inv_le_even (x m : ℕ) (hx : 2 ≤ x) :
    Real.arctan ((x : ℝ)⁻¹) ≤ arctanPartialReal x (2 * m + 1) := by
  have hx0 : (0 : ℝ) ≤ (x : ℝ)⁻¹ := by positivity
  have hx_ne : (x : ℝ) ≠ 0 := by positivity
  have h := arctan_rem_nonneg ((x : ℝ)⁻¹) hx0 (2 * m + 1)
  have h_pow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  have h_sum_eq : (∑ k ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ k * ((x : ℝ)⁻¹) ^ (2 * k + 1) / (2 * k + 1 : ℝ)) =
      arctanPartialReal x (2 * m + 1) := by
    simp only [arctanPartialReal]
    apply Finset.sum_congr rfl
    intro k _
    rw [inv_pow]
    field_simp
  rw [h_pow, h_sum_eq] at h
  linarith

lemma arctan_inv_ge_odd (x m : ℕ) (hx : 2 ≤ x) :
    arctanPartialReal x (2 * m) ≤ Real.arctan ((x : ℝ)⁻¹) := by
  have hx0 : (0 : ℝ) ≤ (x : ℝ)⁻¹ := by positivity
  have hx_ne : (x : ℝ) ≠ 0 := by positivity
  have h := arctan_rem_nonneg ((x : ℝ)⁻¹) hx0 (2 * m)
  have h_pow : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
  have h_sum_eq : (∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * ((x : ℝ)⁻¹) ^ (2 * k + 1) / (2 * k + 1 : ℝ)) =
      arctanPartialReal x (2 * m) := by
    simp only [arctanPartialReal]
    apply Finset.sum_congr rfl
    intro k _
    rw [inv_pow]
    field_simp
  rw [h_pow, h_sum_eq] at h
  linarith


lemma arctanPartialReal_add_two (x k : ℕ) :
    arctanPartialReal x (2 * (k + 1)) =
      arctanPartialReal x (2 * k) +
      1 / ((2 * (2 * k) + 1 : ℝ) * (x : ℝ) ^ (2 * (2 * k) + 1)) -
      1 / ((2 * (2 * k + 1) + 1 : ℝ) * (x : ℝ) ^ (2 * (2 * k + 1) + 1)) := by
  have h_eq : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
  rw [h_eq, arctanPartialReal, Finset.sum_range_succ, Finset.sum_range_succ]
  have h_even_pow : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  have h_odd_pow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, h_even_pow]; norm_num
  rw [h_even_pow, h_odd_pow]
  dsimp [arctanPartialReal]
  push_cast
  ring

lemma arctan_scaled_bounds (x scale m : ℕ) (hx : 2 ≤ x) :
    (arctanLowerScaled x scale m : ℝ) ≤ (scale : ℝ) * Real.arctan ((x : ℝ)⁻¹) ∧
    (scale : ℝ) * Real.arctan ((x : ℝ)⁻¹) ≤ (arctanUpperScaled x scale m : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by decide : 0 < 2) hx
  have h_scale_nonneg : (0 : ℝ) ≤ (scale : ℝ) := Nat.cast_nonneg scale
  have h_loop : ∀ k (acc : ℕ),
      (arctanLowerLoop x scale k acc : ℝ) ≤
        (acc : ℝ) + (scale : ℝ) * arctanPartialReal x (2 * k) := by
    intro k
    induction k with
    | zero => intro acc; simp [arctanLowerLoop, arctanPartialReal]
    | succ k ih =>
        intro acc
        simp only [arctanLowerLoop]
        have h_step := ih (acc + (arctanTerm x scale (2 * k) - (arctanTerm x scale (2 * k + 1) + 1)))
        have h_even := (term_bounds x scale (2 * k) hx_pos).1
        have h_odd  := (term_bounds x scale (2 * k + 1) hx_pos).2
        have h_sum  := arctanPartialReal_add_two x k
        have h_pair_real : 0 ≤ (scale : ℝ) / ((2 * (2 * k) + 1 : ℝ) * (x : ℝ) ^ (2 * (2 * k) + 1)) -
            (scale : ℝ) / ((2 * (2 * k + 1) + 1 : ℝ) * (x : ℝ) ^ (2 * (2 * k + 1) + 1)) := by
          apply sub_nonneg.mpr
          apply div_le_div_of_nonneg_left h_scale_nonneg (by positivity)
          apply mul_le_mul (by linarith)
          · exact pow_le_pow_right₀ (by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hx)) (by omega)
          · positivity
          · positivity
        have h_pair_le : ((arctanTerm x scale (2 * k) - (arctanTerm x scale (2 * k + 1) + 1) : ℕ) : ℝ) ≤
            (scale : ℝ) / ((2 * (2 * k) + 1 : ℝ) * (x : ℝ) ^ (2 * (2 * k) + 1)) -
            (scale : ℝ) / ((2 * (2 * k + 1) + 1 : ℝ) * (x : ℝ) ^ (2 * (2 * k + 1) + 1)) := by
          by_cases h_ge : arctanTerm x scale (2 * k + 1) + 1 ≤ arctanTerm x scale (2 * k)
          · rw [Nat.cast_sub h_ge]; push_cast at *; linarith
          · have h_z : arctanTerm x scale (2 * k) - (arctanTerm x scale (2 * k + 1) + 1) = 0 :=
              Nat.sub_eq_zero_of_le (le_of_lt (Nat.lt_of_not_le h_ge))
            rw [h_z, Nat.cast_zero]
            exact h_pair_real
        have h_mul_sum : (scale : ℝ) * arctanPartialReal x (2 * (k + 1)) =
            (scale : ℝ) * arctanPartialReal x (2 * k) +
            ((scale : ℝ) / ((2 * (2 * k) + 1 : ℝ) * (x : ℝ) ^ (2 * (2 * k) + 1)) -
             (scale : ℝ) / ((2 * (2 * k + 1) + 1 : ℝ) * (x : ℝ) ^ (2 * (2 * k + 1) + 1))) := by
          rw [h_sum]; push_cast; ring
        rw [Nat.cast_add] at h_step
        linarith
  constructor
  · have h1 := h_loop m 0
    simp only [Nat.cast_zero, zero_add] at h1
    have h2 := mul_le_mul_of_nonneg_left (arctan_inv_ge_odd x m hx) h_scale_nonneg
    exact le_trans h1 h2
  · have h_even_last := (term_bounds x scale (2 * m) hx_pos).2
    have h_ind : ∀ k (acc : ℕ),
        (acc : ℝ) + (scale : ℝ) * arctanPartialReal x (2 * k) ≤
          (arctanLowerLoop x scale k acc : ℝ) + (k : ℝ) := by
      intro k
      induction k with
      | zero => intro acc; simp [arctanLowerLoop, arctanPartialReal]
      | succ k ih =>
          intro acc
          simp only [arctanLowerLoop]
          have h_even := (term_bounds x scale (2 * k) hx_pos).2
          have h_odd  := (term_bounds x scale (2 * k + 1) hx_pos).1
          have h_step := ih (acc + (arctanTerm x scale (2 * k) - (arctanTerm x scale (2 * k + 1) + 1)))
          have h_sub  := le_cast_sub_real (arctanTerm x scale (2 * k)) (arctanTerm x scale (2 * k + 1) + 1)
          have h_sum  := arctanPartialReal_add_two x k
          have h_mul_sum : (scale : ℝ) * arctanPartialReal x (2 * (k + 1)) =
              (scale : ℝ) * arctanPartialReal x (2 * k) +
              (scale : ℝ) / ((2 * (2 * k) + 1 : ℝ) * (x : ℝ) ^ (2 * (2 * k) + 1)) -
              (scale : ℝ) / ((2 * (2 * k + 1) + 1 : ℝ) * (x : ℝ) ^ (2 * (2 * k + 1) + 1)) := by
            rw [h_sum]; push_cast; ring
          rw [Nat.cast_add] at h_step ⊢
          push_cast at h_sub h_even h_odd
          linarith
    have h_diff : (scale : ℝ) * arctanPartialReal x (2 * m) ≤
        (arctanLowerScaled x scale m : ℝ) + (m : ℝ) := by
      simpa [arctanLowerScaled] using h_ind m 0
    have h_succ : arctanPartialReal x (2 * m + 1) =
        arctanPartialReal x (2 * m) +
        1 / ((2 * (2 * m) + 1 : ℝ) * (x : ℝ) ^ (2 * (2 * m) + 1)) := by
      rw [arctanPartialReal, Finset.sum_range_succ]
      have h_even_pow : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
      rw [h_even_pow]
      dsimp [arctanPartialReal]
      push_cast
      ring
    have h_mul_succ : (scale : ℝ) * arctanPartialReal x (2 * m + 1) =
        (scale : ℝ) * arctanPartialReal x (2 * m) +
        (scale : ℝ) / ((2 * (2 * m) + 1 : ℝ) * (x : ℝ) ^ (2 * (2 * m) + 1)) := by
      rw [h_succ]; push_cast; ring
    have h_partial_upper : (scale : ℝ) * arctanPartialReal x (2 * m + 1) ≤
        (arctanUpperScaled x scale m : ℝ) := by
      simp only [arctanUpperScaled]
      push_cast at h_even_last ⊢
      linarith
    have h2 := mul_le_mul_of_nonneg_left (arctan_inv_le_even x m hx) h_scale_nonneg
    exact le_trans h2 h_partial_upper


theorem machin_pi_bounds_gen (N_L N_U m1 m2 S_nat : ℕ) (hS : 0 < S_nat)
    (h_low_nat : N_L * 10 ^ 10 ≤
      16 * arctanLowerScaled 5 ((S_nat * 10 ^ 10) * 10 ^ 10) m1 -
      4 * arctanUpperScaled 239 ((S_nat * 10 ^ 10) * 10 ^ 10) m2)
    (h_high_nat :
      16 * arctanUpperScaled 5 ((S_nat * 10 ^ 10) * 10 ^ 10) m1 -
      4 * arctanLowerScaled 239 ((S_nat * 10 ^ 10) * 10 ^ 10) m2 + 10 ^ 10 ≤
      N_U * 10 ^ 10) :
    (((N_L : ℚ) / ((S_nat : ℚ) * (10 : ℚ) ^ 10) : ℚ) : ℝ) ≤ Real.pi ∧
    Real.pi ≤ (((N_U : ℚ) / ((S_nat : ℚ) * (10 : ℚ) ^ 10) : ℚ) : ℝ) := by
  have hS_pos  : (0 : ℝ) < (S_nat : ℝ) := Nat.cast_pos.mpr hS
  have hG_pos  : (0 : ℝ) < (10 : ℝ) ^ 10 := by positivity
  have hB1_pos : (0 : ℝ) < (S_nat : ℝ) * (10 : ℝ) ^ 10 := mul_pos hS_pos hG_pos
  have h5   := arctan_scaled_bounds 5 ((S_nat * 10 ^ 10) * 10 ^ 10) m1 (by decide)
  have h239 := arctan_scaled_bounds 239 ((S_nat * 10 ^ 10) * 10 ^ 10) m2 (by decide)
  have h_pi := pi_eq_machin
  have h_scale_eq : (((S_nat * 10 ^ 10) * 10 ^ 10 : ℕ) : ℝ) =
      ((S_nat : ℝ) * (10 : ℝ) ^ 10) * (10 : ℝ) ^ 10 := by
    push_cast; ring
  rw [h_scale_eq] at h5 h239
  constructor
  · rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
    rw [div_le_iff₀ hB1_pos]
    have h_sub : (((16 * arctanLowerScaled 5 ((S_nat * 10 ^ 10) * 10 ^ 10) m1 -
        4 * arctanUpperScaled 239 ((S_nat * 10 ^ 10) * 10 ^ 10) m2 : ℕ) : ℝ)) ≤
        16 * (arctanLowerScaled 5 ((S_nat * 10 ^ 10) * 10 ^ 10) m1 : ℝ) -
        4 * (arctanUpperScaled 239 ((S_nat * 10 ^ 10) * 10 ^ 10) m2 : ℝ) := by
      by_cases h_ge : 4 * arctanUpperScaled 239 ((S_nat * 10 ^ 10) * 10 ^ 10) m2 ≤
          16 * arctanLowerScaled 5 ((S_nat * 10 ^ 10) * 10 ^ 10) m1
      · rw [Nat.cast_sub h_ge]; push_cast; linarith
      · have h_zero : 16 * arctanLowerScaled 5 ((S_nat * 10 ^ 10) * 10 ^ 10) m1 -
            4 * arctanUpperScaled 239 ((S_nat * 10 ^ 10) * 10 ^ 10) m2 = 0 :=
          Nat.sub_eq_zero_of_le (le_of_lt (Nat.lt_of_not_le h_ge))
        rw [h_zero] at h_low_nat
        simp only [h_zero, Nat.cast_zero]
        have hNL0 : N_L = 0 := by
          have : 0 < 10 ^ 10 := by decide
          nlinarith
        subst hNL0
        simp only [Nat.cast_zero, zero_mul]
        have : 0 ≤ 16 * (((S_nat : ℝ) * 10 ^ 10) * 10 ^ 10 * Real.arctan 5⁻¹) -
            4 * (((S_nat : ℝ) * 10 ^ 10) * 10 ^ 10 * Real.arctan 239⁻¹) := by
          have h_eq : 16 * (((S_nat : ℝ) * 10 ^ 10) * 10 ^ 10 * Real.arctan 5⁻¹) -
              4 * (((S_nat : ℝ) * 10 ^ 10) * 10 ^ 10 * Real.arctan 239⁻¹) =
              Real.pi * (((S_nat : ℝ) * 10 ^ 10) * 10 ^ 10) := by rw [h_pi]; ring
          rw [h_eq]
          exact mul_nonneg (le_of_lt Real.pi_pos) (by positivity)
        linarith
    have h_in : (N_L : ℝ) * (10 : ℝ) ^ 10 ≤
        (((16 * arctanLowerScaled 5 ((S_nat * 10 ^ 10) * 10 ^ 10) m1 -
           4 * arctanUpperScaled 239 ((S_nat * 10 ^ 10) * 10 ^ 10) m2 : ℕ) : ℝ)) := by
      have h_raw : ((N_L * 10 ^ 10 : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr h_low_nat
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h_raw
    have h_lin : (N_L : ℝ) * (10 : ℝ) ^ 10 ≤
        16 * (((S_nat : ℝ) * 10 ^ 10) * 10 ^ 10 * Real.arctan 5⁻¹) -
        4 * (((S_nat : ℝ) * 10 ^ 10) * 10 ^ 10 * Real.arctan 239⁻¹) := by
      linarith
    have h_fac : 16 * (((S_nat : ℝ) * 10 ^ 10) * 10 ^ 10 * Real.arctan 5⁻¹) -
        4 * (((S_nat : ℝ) * 10 ^ 10) * 10 ^ 10 * Real.arctan 239⁻¹) =
        (Real.pi * ((S_nat : ℝ) * 10 ^ 10)) * (10 : ℝ) ^ 10 := by
      rw [h_pi]; ring
    rw [h_fac] at h_lin
    exact le_of_mul_le_mul_right h_lin hG_pos
  · rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
    rw [le_div_iff₀ hB1_pos]
    have h_sub := le_cast_sub_real
      (16 * arctanUpperScaled 5 ((S_nat * 10 ^ 10) * 10 ^ 10) m1)
      (4 * arctanLowerScaled 239 ((S_nat * 10 ^ 10) * 10 ^ 10) m2)
    have h_in : _ ≤ ((N_U * 10 ^ 10 : ℕ) : ℝ) := Nat.cast_le.mpr h_high_nat
    push_cast at h_in h_sub
    have h_lin : 16 * (((S_nat : ℝ) * 10 ^ 10) * 10 ^ 10 * Real.arctan 5⁻¹) -
        4 * (((S_nat : ℝ) * 10 ^ 10) * 10 ^ 10 * Real.arctan 239⁻¹) ≤ (N_U : ℝ) * (10 : ℝ) ^ 10 := by
      linarith
    have h_fac : 16 * (((S_nat : ℝ) * 10 ^ 10) * 10 ^ 10 * Real.arctan 5⁻¹) -
        4 * (((S_nat : ℝ) * 10 ^ 10) * 10 ^ 10 * Real.arctan 239⁻¹) =
        (Real.pi * ((S_nat : ℝ) * 10 ^ 10)) * (10 : ℝ) ^ 10 := by
      rw [h_pi]; ring
    rw [h_fac] at h_lin
    exact le_of_mul_le_mul_right h_lin hG_pos

def S10000 : ℕ := Nat.pow 10 10000

theorem machin_pi_bounds (N_L N_U m1 m2 : ℕ)
    (h_low_nat : N_L * 10 ^ 10 ≤
      16 * arctanLowerScaled 5 ((S10000 * 10 ^ 10) * 10 ^ 10) m1 -
      4 * arctanUpperScaled 239 ((S10000 * 10 ^ 10) * 10 ^ 10) m2)
    (h_high_nat :
      16 * arctanUpperScaled 5 ((S10000 * 10 ^ 10) * 10 ^ 10) m1 -
      4 * arctanLowerScaled 239 ((S10000 * 10 ^ 10) * 10 ^ 10) m2 + 10 ^ 10 ≤
      N_U * 10 ^ 10) :
    (((N_L : ℚ) / ((10 : ℚ) ^ 10000 * (10 : ℚ) ^ 10) : ℚ) : ℝ) ≤ Real.pi ∧
    Real.pi ≤ (((N_U : ℚ) / ((10 : ℚ) ^ 10000 * (10 : ℚ) ^ 10) : ℚ) : ℝ) := by
  have h10 : 0 < 10 := Nat.zero_lt_succ 9
  have h := machin_pi_bounds_gen N_L N_U m1 m2 S10000 (Nat.pow_pos h10) h_low_nat h_high_nat
  have hS_cast : ((S10000 : ℚ) : ℝ) = (10 : ℝ) ^ 10000 := by
    dsimp [S10000]
    rw [Rat.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
  rw [hS_cast] at h
  exact h

end Pi10000Cert
