import Pi10000Cert.Bridge
import Pi10000Cert.MachinBounds
import Pi10000Cert.Data

namespace Pi10000Cert

theorem machin_low_nat :
    PiLowerInteger * 10 ^ 10 ≤
      16 * arctanLowerScaled 5 ((S10000 * 10 ^ 10) * 10 ^ 10) m1 -
      4 * arctanUpperScaled 239 ((S10000 * 10 ^ 10) * 10 ^ 10) m2 := by
  decide

theorem machin_high_nat :
    16 * arctanUpperScaled 5 ((S10000 * 10 ^ 10) * 10 ^ 10) m1 -
    4 * arctanLowerScaled 239 ((S10000 * 10 ^ 10) * 10 ^ 10) m2 + 10 ^ 10 ≤
    PiUpperInteger * 10 ^ 10 := by
  decide

theorem pi_lower_certified :
    (((PiLowerInteger : ℚ) / ((10 : ℚ) ^ 10000 * (10 : ℚ) ^ 10) : ℚ) : ℝ) ≤ Real.pi :=
  (machin_pi_bounds PiLowerInteger PiUpperInteger m1 m2 machin_low_nat machin_high_nat).1

theorem pi_upper_certified :
    Real.pi ≤ (((PiUpperInteger : ℚ) / ((10 : ℚ) ^ 10000 * (10 : ℚ) ^ 10) : ℚ) : ℝ) :=
  (machin_pi_bounds PiLowerInteger PiUpperInteger m1 m2 machin_low_nat machin_high_nat).2

theorem integer_lower_certified :
    P10000Integer * 10 ^ 10 ≤ 25 * PiLowerInteger := by
  decide

theorem integer_upper_certified :
    25 * PiUpperInteger < (P10000Integer + 1) * 10 ^ 10 := by
  decide

/-- Vollständig ausgestelltes, parameterfreies Zertifikat für 25 * π * 10^10000 -/
theorem P10000_zertifiziert :
    (P10000Integer : ℝ) ≤
      25 * Real.pi * (10 : ℝ) ^ 10000 ∧
    25 * Real.pi * (10 : ℝ) ^ 10000 <
      (P10000Integer : ℝ) + 1 := by
  exact zertifikat_festkomma
    P10000Integer
    PiLowerInteger
    PiUpperInteger
    pi_lower_certified
    pi_upper_certified
    integer_lower_certified
    integer_upper_certified

#print axioms P10000_zertifiziert

end Pi10000Cert
