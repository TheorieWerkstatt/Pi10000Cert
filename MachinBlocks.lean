import MachinBounds

namespace Pi10000Cert

/-- Exact contribution of a Taylor pair, using truncated Nat subtraction. -/
def machinPair (x scale i : ℕ) : ℕ :=
  arctanTerm x scale (2 * i) - (arctanTerm x scale (2 * i + 1) + 1)

/-- Sum over the half-open index interval [a,b). -/
def B_low (x scale a b : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico a b, machinPair x scale i

/-- Additivity of the exact natural-number blocks. -/
theorem B_low_add (x scale a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    B_low x scale a c = B_low x scale a b + B_low x scale b c := by
  unfold B_low
  exact (Finset.sum_Ico_consecutive (machinPair x scale) hab hbc).symm

/-- The tail-recursive accumulator is exactly a finite sum. -/
theorem lowerLoop_eq_sum (x scale m acc : ℕ) :
    arctanLowerLoop x scale m acc = acc + B_low x scale 0 m := by
  induction m generalizing acc with
  | zero => simp [arctanLowerLoop, B_low]
  | succ n ih =>
      rw [arctanLowerLoop, ih]
      rw [show B_low x scale 0 (n + 1) =
        B_low x scale 0 n + machinPair x scale n by
          have h := Finset.sum_Ico_consecutive
            (machinPair x scale) (Nat.zero_le n) (Nat.le_succ n)
          simp only [Finset.sum_Ico_succ_top] at h
          simpa only [B_low] using h.symm]
      simp only [machinPair]
      omega

/-- Exact correspondence with the existing implementation. -/
theorem lowerScaled_eq_block (x scale m : ℕ) :
    arctanLowerScaled x scale m = B_low x scale 0 m := by
  simpa [arctanLowerScaled] using lowerLoop_eq_sum x scale m 0

/-- Division witness: quotient and remainder are checked in Nat. -/
theorem arctanTerm_of_witness (x scale k q r : ℕ)
    (hd : 0 < (2 * k + 1) * x ^ (2 * k + 1))
    (heq : scale = q * ((2 * k + 1) * x ^ (2 * k + 1)) + r)
    (hr : r < (2 * k + 1) * x ^ (2 * k + 1)) :
    arctanTerm x scale k = q := by
  unfold arctanTerm
  rw [heq]
  have hmod : r / ((2 * k + 1) * x ^ (2 * k + 1)) = 0 :=
    Nat.div_eq_of_lt hr
  have hq : (q * ((2 * k + 1) * x ^ (2 * k + 1)) + r) /
      ((2 * k + 1) * x ^ (2 * k + 1)) = q := by
    rw [Nat.mul_comm q ((2 * k + 1) * x ^ (2 * k + 1))]
    rw [Nat.mul_add_div hd]
    omega
  simpa only [Nat.mul_comm] using hq

end Pi10000Cert
