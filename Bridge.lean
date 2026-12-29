import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Pi10000Cert

/-- Allgemeines Skalierungs-Theorem ohne Auswertung großer Exponenten -/
theorem zertifikat_skaliert (K : ℕ) (L U S : ℚ)
    (hS : 0 ≤ S)
    (hL : (L : ℝ) ≤ Real.pi)
    (hU : Real.pi ≤ (U : ℝ))
    (h_low  : (K : ℚ) ≤ 25 * L * S)
    (h_high : 25 * U * S < (K : ℚ) + 1) :
    (K : ℝ) ≤ 25 * Real.pi * (S : ℝ) ∧
    25 * Real.pi * (S : ℝ) < (K : ℝ) + 1 := by
  have hS_R : (0 : ℝ) ≤ (S : ℝ) := Rat.cast_nonneg.mpr hS
  have h25_R : (0 : ℝ) ≤ (25 : ℝ) := Nat.cast_nonneg 25
  have h_low_R : (K : ℝ) ≤ 25 * (L : ℝ) * (S : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr h_low
    rw [Rat.cast_natCast, Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat] at h
    exact h
  have h_high_R : 25 * (U : ℝ) * (S : ℝ) < (K : ℝ) + 1 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr h_high
    rw [Rat.cast_add, Rat.cast_natCast, Rat.cast_one, Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat] at h
    exact h
  exact ⟨
    le_trans h_low_R (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL h25_R) hS_R),
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU h25_R) hS_R) h_high_R
  ⟩

/-- Abstraktes Festkomma-Lemma über beliebigem S > 0 -/
theorem zertifikat_festkomma_gen (K N_L N_U : ℕ) (S : ℚ)
    (hS_pos : 0 < S)
    (hL : (((N_L : ℚ) / (S * (10 : ℚ) ^ 10) : ℚ) : ℝ) ≤ Real.pi)
    (hU : Real.pi ≤ (((N_U : ℚ) / (S * (10 : ℚ) ^ 10) : ℚ) : ℝ))
    (h_nat_low  : K * 10 ^ 10 ≤ 25 * N_L)
    (h_nat_high : 25 * N_U < (K + 1) * 10 ^ 10) :
    (K : ℝ) ≤ 25 * Real.pi * (S : ℝ) ∧
    25 * Real.pi * (S : ℝ) < (K : ℝ) + 1 := by
  have hB_pos : (0 : ℚ) < (10 : ℚ) ^ 10 := by norm_num
  have hSB_pos : 0 < S * (10 : ℚ) ^ 10 := mul_pos hS_pos hB_pos
  have h_low : (K : ℚ) ≤ 25 * ((N_L : ℚ) / (S * (10 : ℚ) ^ 10)) * S := by
    have hq : (K : ℚ) * (10 : ℚ) ^ 10 ≤ 25 * (N_L : ℚ) := by exact_mod_cast h_nat_low
    calc (K : ℚ)
        = ((K : ℚ) * (S * (10 : ℚ) ^ 10)) / (S * (10 : ℚ) ^ 10) :=
            (mul_div_cancel_right₀ _ (ne_of_gt hSB_pos)).symm
      _ ≤ (25 * (N_L : ℚ) * S) / (S * (10 : ℚ) ^ 10) := by
            apply div_le_div_of_nonneg_right _ (le_of_lt hSB_pos)
            calc (K : ℚ) * (S * (10 : ℚ) ^ 10)
                = ((K : ℚ) * (10 : ℚ) ^ 10) * S := by ring
              _ ≤ (25 * (N_L : ℚ)) * S := mul_le_mul_of_nonneg_right hq (le_of_lt hS_pos)
      _ = 25 * ((N_L : ℚ) / (S * (10 : ℚ) ^ 10)) * S := by ring
  have h_high : 25 * ((N_U : ℚ) / (S * (10 : ℚ) ^ 10)) * S < (K : ℚ) + 1 := by
    have hq : 25 * (N_U : ℚ) < ((K : ℚ) + 1) * (10 : ℚ) ^ 10 := by exact_mod_cast h_nat_high
    calc 25 * ((N_U : ℚ) / (S * (10 : ℚ) ^ 10)) * S
        = (25 * (N_U : ℚ) * S) / (S * (10 : ℚ) ^ 10) := by ring
      _ < (((K : ℚ) + 1) * (S * (10 : ℚ) ^ 10)) / (S * (10 : ℚ) ^ 10) := by
            apply div_lt_div_of_pos_right _ hSB_pos
            calc 25 * (N_U : ℚ) * S
                < (((K : ℚ) + 1) * (10 : ℚ) ^ 10) * S := mul_lt_mul_of_pos_right hq hS_pos
              _ = ((K : ℚ) + 1) * (S * (10 : ℚ) ^ 10) := by ring
      _ = (K : ℚ) + 1 := mul_div_cancel_right₀ _ (ne_of_gt hSB_pos)
  exact zertifikat_skaliert K _ _ S (le_of_lt hS_pos) hL hU h_low h_high

/-- Festkomma-Brücke für 10.000 Nachkommastellen + 10 Schutzstellen Puffer -/
theorem zertifikat_festkomma (K N_L N_U : ℕ)
    (hL : (((N_L : ℚ) / ((10 : ℚ) ^ 10000 * (10 : ℚ) ^ 10) : ℚ) : ℝ) ≤ Real.pi)
    (hU : Real.pi ≤ (((N_U : ℚ) / ((10 : ℚ) ^ 10000 * (10 : ℚ) ^ 10) : ℚ) : ℝ))
    (h_nat_low  : K * 10 ^ 10 ≤ 25 * N_L)
    (h_nat_high : 25 * N_U < (K + 1) * 10 ^ 10) :
    (K : ℝ) ≤ 25 * Real.pi * (10 : ℝ) ^ 10000 ∧
    25 * Real.pi * (10 : ℝ) ^ 10000 < (K : ℝ) + 1 := by
  have h10 : (0 : ℚ) < 10 := by norm_num
  have h := zertifikat_festkomma_gen K N_L N_U ((10 : ℚ) ^ 10000) (pow_pos h10 10000) hL hU h_nat_low h_nat_high
  rw [Rat.cast_pow, Rat.cast_ofNat] at h
  exact h

end Pi10000Cert
