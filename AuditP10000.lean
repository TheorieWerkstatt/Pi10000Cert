import Certificate
import MachinBounds

-- This file must be elaborated by Lean, not merely scanned by grep.
#check Pi10000Cert.P10000_zertifiziert
#check Pi10000Cert.floor_25pi_exact
#check Pi10000Cert.P_10000_eq_certK

-- Audit the complete mathematical dependency chain.
#print axioms Pi10000Cert.pi_eq_machin
#print axioms Pi10000Cert.machin_pi_bounds_gen
#print axioms Pi10000Cert.machin_low_nat
#print axioms Pi10000Cert.machin_high_nat
#print axioms Pi10000Cert.integer_lower_certified
#print axioms Pi10000Cert.integer_upper_certified
#print axioms Pi10000Cert.P10000_zertifiziert
#print axioms Pi10000Cert.floor_25pi_exact
#print axioms Pi10000Cert.P_10000_eq_certK
