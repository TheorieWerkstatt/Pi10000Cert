import Certificate

namespace Pi10000Cert

/-- Der ganzzahlige Anteil von π · 10^10000 ist exakt certPiDigits. -/
theorem pi_10000_decimal_expansion :
    ⌊Real.pi * (certS : ℝ)⌋₊ = certPiDigits :=
  pi_10000_digits_exact

/-- Extrahiert die k-te Nachkommastelle für 1 ≤ k ≤ 10000. -/
def piDigit (k : ℕ) : ℕ :=
  (certPiDigits / (10 ^ (10000 - k))) % 10

end Pi10000Cert
