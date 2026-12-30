import Bridge
import MachinBounds
import Data

namespace Pi10000Cert

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 10001
/-- Positive untere Zertifikatsgrenze. -/
theorem certNL_pos : 0 < certNL := by
  decide

/-- Zertifikatsskala als Potenz, nicht nur als unkontrollierte Dezimalzahl. -/
theorem certS_eq_pow : certS = 10 ^ 10000 := by
  decide +kernel

theorem certS_pos : 0 < certS := by
  rw [certS_eq_pow]
  positivity

/-- Untere ganzzahlige Machin-Schranke. -/
theorem machin_low_nat :
    certNL * 10 ^ 10 ≤
      16 * arctanLowerScaled 5 ((certS * 10 ^ 10) * 10 ^ 10) certM1 -
      4 * arctanUpperScaled 239 ((certS * 10 ^ 10) * 10 ^ 10) certM2 := by
  decide +kernel

/-- Obere ganzzahlige Machin-Schranke. -/
theorem machin_high_nat :
    16 * arctanUpperScaled 5 ((certS * 10 ^ 10) * 10 ^ 10) certM1 -
      4 * arctanLowerScaled 239 ((certS * 10 ^ 10) * 10 ^ 10) certM2 + 10 ^ 10 ≤
      certNU * 10 ^ 10 := by
  decide +kernel

/-- Die Nat-Subtraktion ist nicht abgeschnitten. -/
theorem machin_no_underflow :
    4 * arctanUpperScaled 239 ((certS * 10 ^ 10) * 10 ^ 10) certM2 ≤
      16 * arctanLowerScaled 5 ((certS * 10 ^ 10) * 10 ^ 10) certM1 := by
  have h := machin_low_nat
  have hp := certNL_pos
  omega

/-- Rationale Pi-Untergrenze. -/
theorem pi_lower_certified :
    (((certNL : ℚ) / ((10 : ℚ) ^ 10000 * (10 : ℚ) ^ 10) : ℚ) : ℝ) ≤ Real.pi := by
  have h := (machin_pi_bounds certS certS_pos certNL certNU certM1 certM2
    machin_low_nat machin_no_underflow machin_high_nat).1
  rw [certS_eq_pow] at h
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

/-- Rationale Pi-Obergrenze. -/
theorem pi_upper_certified :
    Real.pi ≤ (((certNU : ℚ) / ((10 : ℚ) ^ 10000 * (10 : ℚ) ^ 10) : ℚ) : ℝ) := by
  have h := (machin_pi_bounds certS certS_pos certNL certNU certM1 certM2
    machin_low_nat machin_no_underflow machin_high_nat).2
  rw [certS_eq_pow] at h
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

/-- Ganzzahlige Untergrenze. -/
theorem integer_lower_certified :
    certK * 10 ^ 10 ≤ 25 * certNL := by
  decide

/-- Strikte ganzzahlige Obergrenze. -/
theorem integer_upper_certified :
    25 * certNU < (certK + 1) * 10 ^ 10 := by
  decide

/-- Hauptzertifikat. -/
theorem P10000_zertifiziert :
    (certK : ℝ) ≤ 25 * Real.pi * (10 : ℝ) ^ 10000 ∧
    25 * Real.pi * (10 : ℝ) ^ 10000 < (certK : ℝ) + 1 := by
  exact zertifikat_festkomma certK certNL certNU
    pi_lower_certified pi_upper_certified
    integer_lower_certified integer_upper_certified

noncomputable def P_10000 : ℝ :=
  (⌊25 * Real.pi * (10 : ℝ) ^ 10000⌋₊ : ℝ) / (10 : ℝ) ^ 10000

theorem floor_25pi_exact :
    ⌊25 * Real.pi * (10 : ℝ) ^ 10000⌋₊ = certK := by
  have h_lower := P10000_zertifiziert.1
  have h_upper := P10000_zertifiziert.2
  exact (Nat.floor_eq_iff (by positivity)).2 ⟨h_lower, h_upper⟩

theorem P_10000_eq_certK :
    P_10000 = (certK : ℝ) / (10 : ℝ) ^ 10000 := by
  simp only [P_10000, floor_25pi_exact]

#print axioms P10000_zertifiziert
#print axioms floor_25pi_exact
#print axioms P_10000_eq_certK

end Pi10000Cert
