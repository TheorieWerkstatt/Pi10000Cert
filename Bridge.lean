import Pi10000Cert.Certificate
namespace Pi10000Cert
theorem pi_10000_decimal_expansion :
    ⌊Real.pi * (certS : ℝ)⌋₊ = certPiDigits :=
  pi_10000_digits_exact

def piDigit (k : ℕ) : ℕ :=
  (certPiDigits / (10 ^ (10000 - k))) % 10
end Pi10000Cert
