import Certificate

namespace Pi10000Cert

/--
Die entscheidende Ungleichung:

K ≤ 25 * π * 10^10000 < K + 1
-/
theorem main_25pi_bounds :
    (certK : ℝ) ≤
      25 * Real.pi * (certS : ℝ) ∧
    25 * Real.pi * (certS : ℝ) <
      (certK : ℝ) + 1 :=
  cert_25pi_bounds

/--
Exakte Zertifizierung von P_10000.
-/
theorem main_P_10000_certified :
    P_10000 = (certK : ℝ) / (certS : ℝ) :=
  P_10000_eq_certK

/--
