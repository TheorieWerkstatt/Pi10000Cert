import sys
from pathlib import Path

def to_lean_horner_100(n: int) -> str:
    base = 10 ** 100
    if n < base:
        return str(n)
    chunks = []
    while n > 0:
        chunks.append(n % base)
        n //= base
    expr = str(chunks[-1])
    for c in reversed(chunks[:-1]):
        expr = f"({expr}\n    * {base} + {c})"
    return expr

def arctan_lower_scaled(x: int, scale: int, m: int) -> int:
    if m == 0:
        return 0
    acc = 0
    x2 = x * x
    k_even = 2 * (m - 1)
    pow_even = pow(x, 2 * k_even + 1)
    pow_odd  = pow_even * x2
    for i in range(m - 1, -1, -1):
        even_term = scale // ((2 * (2 * i) + 1) * pow_even)
        odd_term  = scale // ((2 * (2 * i + 1) + 1) * pow_odd)
        diff = even_term - (odd_term + 1)
        if diff > 0:
            acc += diff
        if i > 0:
            pow_odd  = pow_even // x2
            pow_even = pow_odd // x2
    return acc

def arctan_upper_from_lower(x: int, scale: int, m: int, lower_val: int) -> int:
    last_even = scale // ((2 * (2 * m) + 1) * pow(x, 2 * (2 * m) + 1))
    return lower_val + last_even + (2 * m + 1)

def main():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)

    digits = int(sys.argv[1]) if len(sys.argv) > 1 else 10000
    assert digits >= 1, "digits muss mindestens 1 sein."
    print(f"Berechne Machin-Schranken für {digits} Nachkommastellen von pi und 25*pi...")

    G = 10 ** 10
    S = 10 ** digits
    scale = (S * G) * G

    m1 = int((digits + 25) / 2.79) + 5
    m2 = int((digits + 25) / 9.51) + 5

    print(f"Verwende m1 = {m1} (für x=5) und m2 = {m2} (für x=239)...")

    low_5    = arctan_lower_scaled(5, scale, m1)
    high_5   = arctan_upper_from_lower(5, scale, m1, low_5)
    low_239  = arctan_lower_scaled(239, scale, m2)
    high_239 = arctan_upper_from_lower(239, scale, m2, low_239)

    lhs_low  = max(0, 16 * low_5 - 4 * high_239)
    lhs_high = max(0, 16 * high_5 - 4 * low_239) + G

    N_L = lhs_low // G
    N_U = (lhs_high + G - 1) // G

    pi_floor_L = N_L // G
    pi_floor_U = N_U // G

    assert S > 0
    assert N_L * G <= lhs_low
    assert lhs_high <= N_U * G
    assert pi_floor_L == pi_floor_U, (
        f"Fehler: Schranken für pi noch zu weit! Differenz: {pi_floor_U - pi_floor_L}"
    )
    assert pi_floor_L * G <= N_L
    assert N_U < (pi_floor_L + 1) * G

    K_L = (25 * N_L) // G
    K_U = (25 * N_U) // G
    assert K_L == K_U, (
        f"Fehler: Schutzstellen reichen nicht für 25*pi! Differenz: {K_U - K_L}"
    )
    assert K_L * G <= 25 * N_L
    assert 25 * N_U < (K_L + 1) * G

    script_dir = Path(__file__).resolve().parent
    if (script_dir / "lakefile.toml").exists():
        root_dir = script_dir
    elif (script_dir.parent / "lakefile.toml").exists():
        root_dir = script_dir.parent
    else:
        raise FileNotFoundError("Abbruch: Keine lakefile.toml im Skript- oder Elternverzeichnis gefunden.")

    pi_str = str(pi_floor_L)
    k_str  = str(K_L)
    print(f"Erfolg! Alle {digits} Nachkommastellen von pi und K sind eindeutig zertifiziert.")
    print(f"pi Start: 3.{pi_str[1:51]}...")
    print(f"K  Start: {k_str[:52]}...")

    data_file = root_dir / "Data.lean"
    cert_file = root_dir / "Certificate.lean"

    with open(data_file, "w", encoding="utf-8") as f:
        f.write("import Mathlib.Data.Nat.Notation\n\n")
        f.write("namespace Pi10000Cert\n\n")
        f.write(f"/-- Zertifikatsdaten für {digits} Nachkommastellen von pi und K = ⌊25·π·10^{digits}⌋ -/\n")
        f.write(f"def certM1 : ℕ := {m1}\n")
        f.write(f"def certM2 : ℕ := {m2}\n\n")
        f.write(f"def certS : ℕ :=\n  {to_lean_horner_100(S)}\n\n")
        f.write(f"def certNL : ℕ :=\n  {to_lean_horner_100(N_L)}\n\n")
        f.write(f"def certNU : ℕ :=\n  {to_lean_horner_100(N_U)}\n\n")
        f.write(f"def certPiDigits : ℕ :=\n  {to_lean_horner_100(pi_floor_L)}\n\n")
        f.write(f"def certK : ℕ :=\n  {to_lean_horner_100(K_L)}\n\n")
        f.write("end Pi10000Cert\n")
    with open(cert_file, "w", encoding="utf-8") as f:
        f.write("import MachinBounds\n")
        f.write("import Data\n")
        f.write("import Mathlib.Algebra.Order.Floor\n")
        f.write("import Mathlib.Data.Real.Archimedean\n\n")
        f.write("namespace Pi10000Cert\n\n")
        f.write("set_option maxRecDepth 200000\n")
        f.write("set_option maxHeartbeats 800000\n\n")
        f.write("lemma floor_pi_mul_eq (S G N_L N_U D : ℕ) (hS : 0 < S) (hG : 0 < G)\n")
        f.write("    (h_bounds :\n")
        f.write("      (((N_L : ℚ) / ((S : ℚ) * (G : ℚ)) : ℚ) : ℝ) ≤ Real.pi ∧\n")
        f.write("      Real.pi ≤ (((N_U : ℚ) / ((S : ℚ) * (G : ℚ)) : ℚ) : ℝ))\n")
        f.write("    (hD_low : D * G ≤ N_L)\n")
        f.write("    (hD_high : N_U < (D + 1) * G) :\n")
        f.write("    ⌊Real.pi * (S : ℝ)⌋₊ = D := by\n")
        f.write("  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS\n")
        f.write("  have hG_pos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG\n")
        f.write("  have hB_pos : (0 : ℝ) < (S : ℝ) * (G : ℝ) := mul_pos hS_pos hG_pos\n")
        f.write("  rw [Nat.floor_eq_iff (mul_nonneg (le_of_lt Real.pi_pos) (le_of_lt hS_pos))]\n")
        f.write("  constructor\n")
        f.write("  · have h1 := h_bounds.1\n")
        f.write("    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast] at h1\n")
        f.write("    rw [div_le_iff₀ hB_pos] at h1\n")
        f.write("    have hD_real : (D : ℝ) * (G : ℝ) ≤ (N_L : ℝ) := by\n")
        f.write("      have h_raw : ((D * G : ℕ) : ℝ) ≤ (N_L : ℝ) := Nat.cast_le.mpr hD_low\n")
        f.write("      rwa [Nat.cast_mul] at h_raw\n")
        f.write("    have h_mul : (D : ℝ) * (G : ℝ) ≤ (Real.pi * (S : ℝ)) * (G : ℝ) := by\n")
        f.write("      calc (D : ℝ) * (G : ℝ)\n")
        f.write("          ≤ (N_L : ℝ) := hD_real\n")
        f.write("        _ ≤ Real.pi * ((S : ℝ) * (G : ℝ)) := h1\n")
        f.write("        _ = (Real.pi * (S : ℝ)) * (G : ℝ) := by ring\n")
        f.write("    exact le_of_mul_le_mul_right h_mul hG_pos\n")
        f.write("  · have h2 := h_bounds.2\n")
        f.write("    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast] at h2\n")
        f.write("    rw [le_div_iff₀ hB_pos] at h2\n")
        f.write("    have hD_real : (N_U : ℝ) < ((D : ℝ) + 1) * (G : ℝ) := by\n")
        f.write("      have h_raw : (N_U : ℝ) < (((D + 1) * G : ℕ) : ℝ) := Nat.cast_lt.mpr hD_high\n")
        f.write("      rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h_raw\n")
        f.write("    have h_mul : (Real.pi * (S : ℝ)) * (G : ℝ) < ((D : ℝ) + 1) * (G : ℝ) := by\n")
        f.write("      calc (Real.pi * (S : ℝ)) * (G : ℝ)\n")
        f.write("          = Real.pi * ((S : ℝ) * (G : ℝ)) := by ring\n")
        f.write("        _ ≤ (N_U : ℝ) := h2\n")
        f.write("        _ < ((D : ℝ) + 1) * (G : ℝ) := hD_real\n")
        f.write("    exact lt_of_mul_lt_mul_right h_mul (le_of_lt hG_pos)\n\n")
        f.write("lemma floor_25pi_mul_eq (S G N_L N_U K : ℕ) (hS : 0 < S) (hG : 0 < G)\n")
        f.write("    (h_bounds :\n")
        f.write("      (((N_L : ℚ) / ((S : ℚ) * (G : ℚ)) : ℚ) : ℝ) ≤ Real.pi ∧\n")
        f.write("      Real.pi ≤ (((N_U : ℚ) / ((S : ℚ) * (G : ℚ)) : ℚ) : ℝ))\n")
        f.write("    (hK_low : K * G ≤ 25 * N_L)\n")
        f.write("    (hK_high : 25 * N_U < (K + 1) * G) :\n")
        f.write("    (K : ℝ) ≤ 25 * Real.pi * (S : ℝ) ∧ 25 * Real.pi * (S : ℝ) < (K : ℝ) + 1 := by\n")
        f.write("  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS\n")
        f.write("  have hG_pos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG\n")
        f.write("  have hB_pos : (0 : ℝ) < (S : ℝ) * (G : ℝ) := mul_pos hS_pos hG_pos\n")
        f.write("  constructor\n")
        f.write("  · have h1 := h_bounds.1\n")
        f.write("    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast] at h1\n")
        f.write("    rw [div_le_iff₀ hB_pos] at h1\n")
        f.write("    have hK_real : (K : ℝ) * (G : ℝ) ≤ 25 * (N_L : ℝ) := by\n")
        f.write("      have h_raw : ((K * G : ℕ) : ℝ) ≤ ((25 * N_L : ℕ) : ℝ) := Nat.cast_le.mpr hK_low\n")
        f.write("      push_cast at h_raw\n")
        f.write("      exact h_raw\n")
        f.write("    have h_mul : (K : ℝ) * (G : ℝ) ≤ (25 * Real.pi * (S : ℝ)) * (G : ℝ) := by\n")
        f.write("      calc (K : ℝ) * (G : ℝ)\n")
        f.write("          ≤ 25 * (N_L : ℝ) := hK_real\n")
        f.write("        _ ≤ 25 * (Real.pi * ((S : ℝ) * (G : ℝ))) := mul_le_mul_of_nonneg_left h1 (by norm_num)\n")
        f.write("        _ = (25 * Real.pi * (S : ℝ)) * (G : ℝ) := by ring\n")
        f.write("    exact le_of_mul_le_mul_right h_mul hG_pos\n")
        f.write("  · have h2 := h_bounds.2\n")
        f.write("    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast] at h2\n")
        f.write("    rw [le_div_iff₀ hB_pos] at h2\n")
        f.write("    have hK_real : 25 * (N_U : ℝ) < ((K : ℝ) + 1) * (G : ℝ) := by\n")
        f.write("      have h_raw : ((25 * N_U : ℕ) : ℝ) < (((K + 1) * G : ℕ) : ℝ) := Nat.cast_lt.mpr hK_high\n")
        f.write("      push_cast at h_raw\n")
        f.write("      exact h_raw\n")
        f.write("    have h_mul : (25 * Real.pi * (S : ℝ)) * (G : ℝ) < ((K : ℝ) + 1) * (G : ℝ) := by\n")
        f.write("      calc (25 * Real.pi * (S : ℝ)) * (G : ℝ)\n")
        f.write("          = 25 * (Real.pi * ((S : ℝ) * (G : ℝ))) := by ring\n")
        f.write("        _ ≤ 25 * (N_U : ℝ) := mul_le_mul_of_nonneg_left h2 (by norm_num)\n")
        f.write("        _ < ((K : ℝ) + 1) * (G : ℝ) := hK_real\n")
        f.write("    exact lt_of_mul_lt_mul_right h_mul (le_of_lt hG_pos)\n\n")
        f.write("theorem h_S_pos : 0 < certS := by\n")
        f.write("  native_decide\n\n")
        f.write("theorem h_G_pos : (0 : ℕ) < 10000000000 := by\n")
        f.write("  native_decide\n\n")
        f.write("theorem h_low_cert :\n")
        f.write("    certNL * 10000000000 ≤\n")
        f.write("      16 * arctanLowerScaled 5 ((certS * 10000000000) * 10000000000) certM1 -\n")
        f.write("      4 * arctanUpperScaled 239 ((certS * 10000000000) * 10000000000) certM2 := by\n")
        f.write("  native_decide\n\n")
        f.write("theorem h_high_cert :\n")
        f.write("    16 * arctanUpperScaled 5 ((certS * 10000000000) * 10000000000) certM1 -\n")
        f.write("    4 * arctanLowerScaled 239 ((certS * 10000000000) * 10000000000) certM2 + 10000000000 ≤\n")
        f.write("      certNU * 10000000000 := by\n")
        f.write("  native_decide\n\n")
        f.write("theorem h_D_low : certPiDigits * 10000000000 ≤ certNL := by\n")
        f.write("  native_decide\n\n")
        f.write("theorem h_D_high : certNU < (certPiDigits + 1) * 10000000000 := by\n")
        f.write("  native_decide\n\n")
        f.write("theorem h_K_low : certK * 10000000000 ≤ 25 * certNL := by\n")
        f.write("  native_decide\n\n")
        f.write("theorem h_K_high : 25 * certNU < (certK + 1) * 10000000000 := by\n")
        f.write("  native_decide\n\n")
        f.write("attribute [local irreducible] certS certNL certNU certPiDigits certK\n\n")
        f.write("theorem pi_10000_bounds :\n")
        f.write("    (((certNL : ℚ) / ((certS : ℚ) * (10000000000 : ℚ)) : ℚ) : ℝ) ≤ Real.pi ∧\n")
        f.write("    Real.pi ≤ (((certNU : ℚ) / ((certS : ℚ) * (10000000000 : ℚ)) : ℚ) : ℝ) :=\n")
        f.write("  machin_pi_bounds_gen certNL certNU certM1 certM2 certS 10000000000 h_S_pos h_G_pos h_low_cert h_high_cert\n\n")
        f.write("theorem pi_10000_digits_exact :\n")
        f.write("    ⌊Real.pi * (certS : ℝ)⌋₊ = certPiDigits :=\n")
        f.write("  floor_pi_mul_eq certS 10000000000 certNL certNU certPiDigits h_S_pos h_G_pos pi_10000_bounds h_D_low h_D_high\n\n")
        f.write("theorem cert_25pi_bounds :\n")
        f.write("    (certK : ℝ) ≤ 25 * Real.pi * (certS : ℝ) ∧\n")
        f.write("    25 * Real.pi * (certS : ℝ) < (certK : ℝ) + 1 :=\n")
        f.write("  floor_25pi_mul_eq certS 10000000000 certNL certNU certK h_S_pos h_G_pos pi_10000_bounds h_K_low h_K_high\n\n")
        f.write("theorem floor_25pi_exact :\n")
        f.write("    ⌊25 * Real.pi * (certS : ℝ)⌋₊ = certK := by\n")
        f.write("  rw [Nat.floor_eq_iff (by positivity)]\n")
        f.write("  exact cert_25pi_bounds\n\n")
        f.write("noncomputable def P_10000 : ℝ :=\n")
        f.write("  (⌊25 * Real.pi * (certS : ℝ)⌋₊ : ℝ) / (certS : ℝ)\n\n")
        f.write("theorem P_10000_eq_certK :\n")
        f.write("    P_10000 = (certK : ℝ) / (certS : ℝ) := by\n")
        f.write("  unfold P_10000\n")
        f.write("  rw [floor_25pi_exact]\n\n")
        f.write("#print axioms P_10000_eq_certK\n\n")
        f.write("end Pi10000Cert\n")

    print(f"Dateien erfolgreich geschrieben:\n  - {data_file}\n  - {cert_file}")

if __name__ == "__main__":
    main()



