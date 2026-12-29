import MachinBounds
import Data
import Mathlib

namespace Pi10000Cert

private def guard : ℕ := 10 ^ 10

def certScale : ℕ := certS * guard * guard

/-- The two numerical premises are not yet discharged by kernel certificates. -/
def numericalLower : Prop :=
  certNL * guard ≤
    16 * arctanLowerScaled 5 certScale certM1 -
    4 * arctanUpperScaled 239 certScale certM2

def numericalUpper : Prop :=
  16 * arctanUpperScaled 5 certScale certM1 -
    4 * arctanLowerScaled 239 certScale certM2 + guard ≤
    certNU * guard

/-- The strict upper inequality is intentionally retained. -/
def integerConditions : Prop :=
  certK * guard ≤ 25 * certNL ∧
  25 * certNU < (certK + 1) * guard

/-- Target statement; not asserted as a proved theorem. -/
def target25Pi : Prop :=
  (certK : ℝ) ≤ 25 * Real.pi * (10 : ℝ) ^ 10000 ∧
  25 * Real.pi * (10 : ℝ) ^ 10000 < (certK : ℝ) + 1

end Pi10000Cert
