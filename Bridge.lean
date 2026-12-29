import Certificate

namespace Pi10000Cert

/-- Zertifizierte Dezimalentwicklung von pi. -/
theorem pi_10000_decimal_expansion :
    ⌊Real.pi * (certS : ℝ)⌋₊ = certPiDigits :=
  pi_10000_digits_exact

/-- Extraktion einer Dezimalstelle. -/
def piDigit (k : ℕ) : ℕ :=
  (certPiDigits / (10 ^ (10000 - k))) % 10

end Pi10000Cert
