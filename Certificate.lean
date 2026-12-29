import MachinBounds
import Data
import Mathlib.Data.Real.Archimedean

namespace Pi10000Cert

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-!
  Zertifikat fuer 25 * pi * 10^10000.
  G = 10^10.

  Axiom-Audit:
  Keine Verwendung von native_decide.
  Keine Verwendung von sorry oder admit.

  Die vollstaendige Kernel-Verifikation
  muss durch den CI-Build bestaetigt werden.
-/

private def G : ℕ := 10000000000

theorem h_S_pos : 0 < certS := by
  decide

theorem h_G_pos : 0 < G := by
  norm_num [G]

theorem h_low_cert :
    certNL * G ≤
      16 * arctanLowerScaled 5
        ((certS * G) * G) certM1 -
      4 * arctanUpperScaled 239
        ((certS * G) * G) certM2 := by
  decide

theorem h_high_cert :
    16 * arctanUpperScaled 5
      ((certS * G) * G) certM1 -
    4 * arctanLowerScaled 239
      ((certS * G) * G) certM2 + G ≤
    certNU * G := by
  decide

theorem h_K_low :
    certK * G ≤ 25 * certNL := by
  decide

theorem h_K_high :
    25 * certNU < (certK + 1) * G := by
  decide

theorem pi_10000_bounds :
    (((certNL : ℚ) /
      ((certS : ℚ) * (G : ℚ)) : ℚ) : ℝ) ≤
        Real.pi ∧
    Real.pi ≤
      (((certNU : ℚ) /
        ((certS : ℚ) * (G : ℚ)) : ℚ) : ℝ) := by
  exact machin_pi_bounds_gen
    certNL certNU certM1 certM2 certS G
    h_S_pos h_G_pos h_low_cert h_high_cert

theorem cert_25pi_bounds :
    (certK : ℝ) ≤
      25 * Real.pi * (certS : ℝ) ∧
    25 * Real.pi * (certS : ℝ) <
      (certK : ℝ) + 1 := by

  have hS : (0 : ℝ) < (certS : ℝ) :=
    Nat.cast_pos.mpr h_S_pos

  have hG : (0 : ℝ) < (G : ℝ) :=
    Nat.cast_pos.mpr h_G_pos

  have hB :
      (0 : ℝ) <
        (certS : ℝ) * (G : ℝ) :=
    mul_pos hS hG

  have hL := pi_10000_bounds.1
  have hU := pi_10000_bounds.2

  rw [Rat.cast_div, Rat.cast_natCast,
      Rat.cast_mul, Rat.cast_natCast] at hL hU

  have hL' :
      (certNL : ℝ) ≤
        Real.pi *
          ((certS : ℝ) * (G : ℝ)) :=
    (div_le_iff₀ hB).mp hL

  have hU' :
      Real.pi *
        ((certS : ℝ) * (G : ℝ)) ≤
          (certNU : ℝ) :=
    (le_div_iff₀ hB).mp hU

  have hkL :
      (certK : ℝ) * (G : ℝ) ≤
        25 * (certNL : ℝ) := by
    exact_mod_cast h_K_low

  have hkU :
      25 * (certNU : ℝ) <
        ((certK : ℝ) + 1) *
          (G : ℝ) := by
    exact_mod_cast h_K_high

  constructor

  · apply (mul_le_mul_right hG).mp
    calc
      (certK : ℝ) * (G : ℝ)
          ≤ 25 * (certNL : ℝ) := hkL

      _ ≤ 25 *
            (Real.pi *
              ((certS : ℝ) * (G : ℝ))) :=
          mul_le_mul_of_nonneg_left
            hL' (by norm_num)

      _ =
          (25 * Real.pi * (certS : ℝ)) *
            (G : ℝ) := by
          ring

  · apply (mul_lt_mul_right hG).mp
    calc
      (25 * Real.pi * (certS : ℝ)) *
          (G : ℝ)
          =
        25 *
          (Real.pi *
            ((certS : ℝ) * (G : ℝ))) := by
          ring

      _ ≤ 25 * (certNU : ℝ) :=
          mul_le_mul_of_nonneg_left
            hU' (by norm_num)

      _ <
          ((certK : ℝ) + 1) *
            (G : ℝ) := hkU

theorem floor_25pi_exact :
    ⌊25 * Real.pi * (certS : ℝ)⌋₊ =
      certK := by
  apply (Nat.floor_eq_iff
    (by positivity :
      0 ≤ 25 * Real.pi * (certS : ℝ))).2
  exact cert_25pi_bounds

noncomputable def P_10000 : ℝ :=
  (⌊25 * Real.pi * (certS : ℝ)⌋₊ : ℝ) /
    (certS : ℝ)

theorem P_10000_eq_certK :
    P_10000 =
      (certK : ℝ) / (certS : ℝ) := by
  unfold P_10000
  rw [floor_25pi_exact]

theorem certS_eq_pow :
    certS = 10 ^ 10000 := by
  decide

theorem P10000_zertifiziert :
    (certK : ℝ) ≤
      25 * Real.pi * (10 : ℝ) ^ 10000 ∧
    25 * Real.pi * (10 : ℝ) ^ 10000 <
      (certK : ℝ) + 1 := by

  have hS :
      (certS : ℝ) =
        (10 : ℝ) ^ 10000 := by
    exact_mod_cast certS_eq_pow

  simpa only [hS] using cert_25pi_bounds

/-!
  Axiom-Audit aller numerischen Zertifikate.
-/

#print axioms h_S_pos
#print axioms h_low_cert
#print axioms h_high_cert
#print axioms h_K_low
#print axioms h_K_high
#print axioms certS_eq_pow

/-!
  Axiom-Audit der beiden Haupttheoreme.
-/

#print axioms P10000_zertifiziert
#print axioms P_10000_eq_certK

end Pi10000Cert
