import Certificate

namespace Pi10000Cert

/--
Hauptzertifikat fuer 25 * pi.

K <= 25 * pi * 10^10000 < K + 1
-/
theorem main_25pi_bounds :
    (certK : ℝ) ≤
      25 * Real.pi * (10 : ℝ) ^ 10000 ∧
    25 * Real.pi * (10 : ℝ) ^ 10000 <
      (certK : ℝ) + 1 :=
  P10000_zertifiziert

/--
Exakter ganzzahliger Anteil von
25 * pi * 10^10000.
-/
theorem main_25pi_floor :
    ⌊25 * Real.pi * (10 : ℝ) ^ 10000⌋₊ =
      certK := by
  have hS :
      (certS : ℝ) = (10 : ℝ) ^ 10000 := by
    exact_mod_cast certS_eq_pow
  simpa only [hS] using floor_25pi_exact

/--
Exakte Zertifizierung von P_10000.
-/
theorem main_P_10000_certified :
    P_10000 =
      (certK : ℝ) / (certS : ℝ) :=
  P_10000_eq_certK

/--
Extrahiert die k-te Dezimalziffer
des zertifizierten Wertes 25 * pi.

Vorgesehener Bereich: 1 <= k <= 10000.
-/
def P10000Digit (k : ℕ) : ℕ :=
  (certK / (10 ^ (10000 - k))) % 10

end Pi10000Cert
