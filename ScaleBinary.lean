import Data

namespace Pi10000Cert

/-- Binäre Zerlegung des Exponenten. -/
theorem exponent_10000_binary :
    (10000 : ℕ) = 8192 + 1024 + 512 + 256 + 16 := by
  norm_num

/-- Symbolische Zerlegung ohne Auswertung der riesigen Dezimalzahl. -/
theorem pow_10000_binary :
    (10 : ℕ) ^ 10000 =
      10 ^ 8192 * 10 ^ 1024 * 10 ^ 512 * 10 ^ 256 * 10 ^ 16 := by
  conv_lhs => rw [exponent_10000_binary]
  simp only [pow_add]

/-- Die konkrete Data-Zahl muss unabhaengig gegen das Produkt geprueft werden. -/
theorem certS_eq_binary_product :
    certS = 10 ^ 8192 * 10 ^ 1024 * 10 ^ 512 * 10 ^ 256 * 10 ^ 16 := by
  norm_num [certS]

/-- Abschluss: gespeicherte Zahl entspricht exakt 10^10000. -/
theorem certS_eq_pow : certS = 10 ^ 10000 := by
  rw [pow_10000_binary]
  exact certS_eq_binary_product

end Pi10000Cert
