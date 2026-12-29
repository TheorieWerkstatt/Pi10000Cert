import Mathlib

namespace Pi10000Cert

/-- Exact integer Taylor term. -/
def arctanTerm (x scale k : ℕ) : ℕ :=
  scale / ((2 * k + 1) * x ^ (2 * k + 1))

def arctanLowerLoop (x scale : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc =>
      arctanLowerLoop x scale i
        (acc + (arctanTerm x scale (2 * i) -
          (arctanTerm x scale (2 * i + 1) + 1)))

def arctanLowerScaled (x scale m : ℕ) : ℕ :=
  arctanLowerLoop x scale m 0

/-- Conservative upper integer bound, aligned with the generator. -/
def arctanUpperScaled (x scale m : ℕ) : ℕ :=
  arctanLowerScaled x scale m + arctanTerm x scale (2 * m) + (2 * m + 1)

end Pi10000Cert
