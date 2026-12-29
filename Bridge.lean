import Certificate
import Mathlib

namespace Pi10000Cert

/-- The exact fixed-point value, with its mathematical definition preserved. -/
noncomputable def P_10000 : ℝ :=
  (⌊25 * Real.pi * (10 : ℝ) ^ 10000⌋₊ : ℝ) /
    (10 : ℝ) ^ 10000

/-- Consequence of the target interval, conditional until it is proved. -/
theorem floor_from_bounds
    (h : target25Pi) :
    ⌊25 * Real.pi * (10 : ℝ) ^ 10000⌋₊ = certK := by
  have hnonneg : 0 ≤ 25 * Real.pi * (10 : ℝ) ^ 10000 := by positivity
  exact (Nat.floor_eq_iff hnonneg).2 h

theorem P_10000_from_bounds
    (h : target25Pi) :
    P_10000 = (certK : ℝ) / (10 : ℝ) ^ 10000 := by
  unfold P_10000
  rw [floor_from_bounds h]

def P10000Digit (k : ℕ) : ℕ :=
  (certK / 10 ^ (10000 - k)) % 10

end Pi10000Cert
