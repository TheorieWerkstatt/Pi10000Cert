import MachinBlockCerts

namespace Pi10000Cert

/-- Scale shared by every numerical certificate. -/
def machinScale : ℕ := (certS * 10 ^ 10) * 10 ^ 10

private theorem scale_eq : machinScale = blockScale := rfl

/-- Certified lower Taylor sums. -/
theorem lower5_value :
    arctanLowerScaled 5 machinScale certM1 = certTaylor5Lower := by
  rw [scale_eq]
  norm_num [certM1, certTaylor5Lower, lower_5_cert]

theorem lower239_value :
    arctanLowerScaled 239 machinScale certM2 = certTaylor239Lower := by
  rw [scale_eq]
  norm_num [certM2, certTaylor239Lower, lower_239_cert]

/-- Upper Taylor values are obtained from the certified lower values. -/
theorem upper5_value :
    arctanUpperScaled 5 machinScale certM1 =
      certTaylor5Lower + 784502 + (2 * certM1 + 1) := by
  unfold arctanUpperScaled
  rw [lower5_value]
  norm_num [arctanTerm, machinScale, certS, certM1]

theorem upper239_value :
    arctanUpperScaled 239 machinScale certM2 =
      certTaylor239Lower + (2 * certM2 + 1) := by
  unfold arctanUpperScaled
  rw [lower239_value]
  norm_num [arctanTerm, machinScale, certS, certM2]

/-- Lower Machin inequality, without evaluating the recursive Taylor loops. -/
theorem machin_low_nat :
    certNL * 10 ^ 10 ≤
      16 * arctanLowerScaled 5 machinScale certM1 -
      4 * arctanUpperScaled 239 machinScale certM2 := by
  rw [lower5_value, upper239_value]
  norm_num [certNL, certTaylor5Lower, certTaylor239Lower, certM2]

/-- Upper Machin inequality, without evaluating the recursive Taylor loops. -/
theorem machin_high_nat :
    16 * arctanUpperScaled 5 machinScale certM1 -
      4 * arctanLowerScaled 239 machinScale certM2 + 10 ^ 10 ≤
      certNU * 10 ^ 10 := by
  rw [upper5_value, lower239_value]
  norm_num [certNU, certTaylor5Lower, certTaylor239Lower, certM1]

end Pi10000Cert
