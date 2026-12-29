import Certificate

namespace Pi10000Cert

/-- Zertifiziert die entscheidende Schranke für 25π: K ≤ 25π · 10^10000 < K + 1. -/
theorem main_25pi_bounds :
    (certK : ℝ) ≤ 25 * Real.pi * (certS : ℝ) ∧
    25 * Real.pi * (certS : ℝ) < (certK : ℝ) + 1 :=
  cert_25pi_bounds

/-- Zertifiziert den ganzzahligen Anteil von 25π · 10^10000. -/
theorem main_25pi_floor :
    ⌊25 * Real.pi * (certS : ℝ)⌋₊ = certK :=
  floor_25pi_exact

/-- Zertifiziert P_10000 = ⌊25π · 10^10000⌋ / 10^10000 = K / 10^10000. -/
theorem main_P_10000_certified :
    P_10000 = (certK : ℝ) / (certS : ℝ) :=
  P_10000_eq_certK

/-- Zertifiziert den ganzzahligen Anteil von π · 10^10000. -/
theorem main_pi_10000_digits :
    ⌊Real.pi * (certS : ℝ)⌋₊ = certPiDigits :=
  pi_10000_digits_exact

/-- Extrahiert die k-te Nachkommastelle von π (für 1 ≤ k ≤ 10000). -/
def piDigit (k : ℕ) : ℕ :=
  (certPiDigits / (10 ^ (10000 - k))) % 10

end Pi10000Cert
