import Bridge
import MachinBounds
import Data
import ScaleBinary
import MachinIntegerCerts

namespace Pi10000Cert

set_option maxRecDepth 8192
/-- Positive untere Zertifikatsgrenze. -/
theorem certNL_pos : 0 < certNL := by
  decide

theorem certS_pos : 0 < certS := by
  rw [certS_eq_pow]
  positivity

/-- Die Nat-Subtraktion ist nicht abgeschnitten. -/
theorem machin_no_underflow :
    4 * arctanUpperScaled 239 ((certS * 10 ^ 10) * 10 ^ 10) certM2 ≤
      16 * arctanLowerScaled 5 ((certS * 10 ^ 10) * 10 ^ 10) certM1 := by
  let A : ℕ := 16 * arctanLowerScaled 5 ((certS * 10 ^ 10) * 10 ^ 10) certM1
  let B : ℕ := 4 * arctanUpperScaled 239 ((certS * 10 ^ 10) * 10 ^ 10) certM2
  have h : certNL * 10 ^ 10 ≤ A - B := by
    simpa only [A, B, machinScale] using machin_low_nat
  have hp : 0 < certNL * 10 ^ 10 := by
    exact Nat.mul_pos certNL_pos (by norm_num)
  have hsub : 0 < A - B := lt_of_lt_of_le hp h
  have hBA : B < A := (Nat.sub_pos_iff_lt).mp hsub
  exact le_of_lt hBA

/-- Rationale Pi-Untergrenze. -/
theorem pi_lower_certified :
    (((certNL : ℚ) / ((10 : ℚ) ^ 10000 * (10 : ℚ) ^ 10) : ℚ) : ℝ) ≤ Real.pi := by
  have h := (machin_pi_bounds certS certS_pos certNL certNU certM1 certM2
    (by simpa only [machinScale] using machin_low_nat) machin_no_underflow
    (by simpa only [machinScale] using machin_high_nat)).1
  rw [certS_eq_pow] at h
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

/-- Rationale Pi-Obergrenze. -/
theorem pi_upper_certified :
    Real.pi ≤ (((certNU : ℚ) / ((10 : ℚ) ^ 10000 * (10 : ℚ) ^ 10) : ℚ) : ℝ) := by
  have h := (machin_pi_bounds certS certS_pos certNL certNU certM1 certM2
    (by simpa only [machinScale] using machin_low_nat) machin_no_underflow
    (by simpa only [machinScale] using machin_high_nat)).2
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
