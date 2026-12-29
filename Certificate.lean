import MachinBounds
import Data
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic

namespace Pi10000Cert

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-!
  Certificate.lean

  Kernelgepruefte Chunk-Architektur.

  WICHTIG:
  Die allgemeinen Blockbeweise sind hier implementiert.
  Die konkreten numerischen Chunk-Zertifikate und damit
  das parameterfreie Haupttheorem sind noch nicht geschlossen.

  Es werden keine sorry-, admit- oder native_decide-
  Beweise verwendet.
-/

private def G : ℕ := 10000000000

abbrev certScale : ℕ :=
  (certS * G) * G

/-!
  1. Originalgetreuer Taylor-Schritt
-/

abbrev taylorStep
    (x scale i acc : ℕ) : ℕ :=
  acc +
    (arctanTerm x scale (2 * i) -
      (arctanTerm x scale (2 * i + 1) + 1))

/-!
  2. Rueckwaerts laufende Chunk-Funktion
-/

def runTaylorBlock
    (x scale : ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | 0, _ + 1, acc => acc
  | i + 1, s + 1, acc =>
      runTaylorBlock x scale i s
        (taylorStep x scale i acc)

/-!
  3. Aequivalenz zur Originalrekursion
-/

theorem runTaylorBlock_eq_arctanLowerLoop
    (x scale rem acc : ℕ) :
    runTaylorBlock x scale rem rem acc =
      arctanLowerLoop x scale rem acc := by
  induction rem generalizing acc with
  | zero =>
      rfl
  | succ i ih =>
      change
        runTaylorBlock x scale i i
          (taylorStep x scale i acc) =
        arctanLowerLoop x scale i
          (taylorStep x scale i acc)
      exact ih _

/-!
  4. Zerlegung in zwei Chunks
-/

theorem runTaylorBlock_add
    (x scale rem s1 s2 acc : ℕ)
    (h : s1 + s2 ≤ rem) :
    runTaylorBlock x scale rem (s1 + s2) acc =
      runTaylorBlock x scale (rem - s1) s2
        (runTaylorBlock x scale rem s1 acc) := by
  induction s1 generalizing rem acc with
  | zero =>
      simp [runTaylorBlock]
  | succ k ih =>
      cases rem with
      | zero =>
          omega
      | succ i =>
          have hk : k + s2 ≤ i := by
            omega
          have hstep :=
            ih i (taylorStep x scale i acc) hk
          change
            runTaylorBlock x scale i (k + s2)
              (taylorStep x scale i acc) =
            runTaylorBlock x scale
              (i + 1 - (k + 1)) s2
              (runTaylorBlock x scale i k
                (taylorStep x scale i acc))
          simpa only [
            Nat.succ_sub_succ_eq_sub
          ] using hstep

/-!
  5. Zertifikatsstruktur
-/

structure TaylorBlock where
  x : ℕ
  scale : ℕ
  startRem : ℕ
  steps : ℕ
  startValue : ℕ
  endValue : ℕ

abbrev ValidTaylorBlock
    (b : TaylorBlock) : Prop :=
  b.steps ≤ b.startRem ∧
  runTaylorBlock
    b.x b.scale b.startRem
    b.steps b.startValue = b.endValue

def checkTaylorBlock
    (b : TaylorBlock) : Bool :=
  decide (b.steps ≤ b.startRem) &&
  decide (
    runTaylorBlock
      b.x b.scale b.startRem
      b.steps b.startValue = b.endValue
  )

theorem checkTaylorBlock_sound
    (b : TaylorBlock)
    (h : checkTaylorBlock b = true) :
    ValidTaylorBlock b := by
  unfold checkTaylorBlock at h
  simp only [
    Bool.and_eq_true,
    decide_eq_true_eq
  ] at h
  exact h

/-!
  6. Symbolische Verbindung zur oberen Schranke
-/

theorem arctanUpperScaled_from_lower
    (x scale m lowerValue : ℕ)
    (h :
      arctanLowerScaled x scale m =
        lowerValue) :
    arctanUpperScaled x scale m =
      lowerValue +
        arctanTerm x scale (2 * m) +
        (m + 1) := by
  unfold arctanUpperScaled
  rw [h]

/-!
  7. Mathematische Hauptbeweiskette

  Die vier numerischen Zertifikate werden als
  explizite Voraussetzungen gefuehrt.

  Das ist noch KEIN parameterfreies Zertifikat.
-/

theorem cert_25pi_bounds_from_witnesses
    (hS : 0 < certS)
    (hG : 0 < G)
    (hLow :
      certNL * G ≤
        16 * arctanLowerScaled 5 certScale certM1 -
        4 * arctanUpperScaled 239 certScale certM2)
    (hHigh :
      16 * arctanUpperScaled 5 certScale certM1 -
        4 * arctanLowerScaled 239 certScale certM2 + G ≤
        certNU * G)
    (hKLow :
      certK * G ≤ 25 * certNL)
    (hKHigh :
      25 * certNU < (certK + 1) * G) :
    (certK : ℝ) ≤
      25 * Real.pi * (certS : ℝ) ∧
    25 * Real.pi * (certS : ℝ) <
      (certK : ℝ) + 1 := by

  have hPi :=
    machin_pi_bounds_gen
      certNL certNU certM1 certM2 certS G
      hS hG hLow hHigh

  have hSR : (0 : ℝ) < (certS : ℝ) :=
    Nat.cast_pos.mpr hS

  have hGR : (0 : ℝ) < (G : ℝ) :=
    Nat.cast_pos.mpr hG

  have hB :
      (0 : ℝ) <
        (certS : ℝ) * (G : ℝ) :=
    mul_pos hSR hGR

  have hL := hPi.1
  have hU := hPi.2

  rw [
    Rat.cast_div,
    Rat.cast_natCast,
    Rat.cast_mul,
    Rat.cast_natCast
  ] at hL hU

  have hL' :
      (certNL : ℝ) ≤
        Real.pi *
          ((certS : ℝ) * (G : ℝ)) :=
    (div_le_iff₀ hB).mp hL

  have hU' :
      Real.pi *
        ((certS : ℝ) * (G : ℝ)) ≤
          (certNU : ℝ) :=
    (le_div_iff₀ hB).mp hU

  have hkL :
      (certK : ℝ) * (G : ℝ) ≤
        25 * (certNL : ℝ) := by
    exact_mod_cast hKLow

  have hkU :
      25 * (certNU : ℝ) <
        ((certK : ℝ) + 1) * (G : ℝ) := by
    exact_mod_cast hKHigh

  constructor

  · apply (mul_le_mul_right hGR).mp
    calc
      (certK : ℝ) * (G : ℝ)
          ≤ 25 * (certNL : ℝ) := hkL
      _ ≤ 25 *
            (Real.pi *
              ((certS : ℝ) * (G : ℝ))) :=
          mul_le_mul_of_nonneg_left
            hL' (by norm_num)
      _ =
          (25 * Real.pi * (certS : ℝ)) *
            (G : ℝ) := by
          ring

  · apply (mul_lt_mul_right hGR).mp
    calc
      (25 * Real.pi * (certS : ℝ)) *
          (G : ℝ)
          =
        25 *
          (Real.pi *
            ((certS : ℝ) * (G : ℝ))) := by
          ring
      _ ≤ 25 * (certNU : ℝ) :=
          mul_le_mul_of_nonneg_left
            hU' (by norm_num)
      _ <
          ((certK : ℝ) + 1) *
            (G : ℝ) := hkU

/-!
  8. Allgemeines Haupttheorem mit expliziten
     Zertifikatsvoraussetzungen
-/

theorem P10000_zertifiziert_from_witnesses
    (hS : 0 < certS)
    (hG : 0 < G)
    (hLow :
      certNL * G ≤
        16 * arctanLowerScaled 5 certScale certM1 -
        4 * arctanUpperScaled 239 certScale certM2)
    (hHigh :
      16 * arctanUpperScaled 5 certScale certM1 -
        4 * arctanLowerScaled 239 certScale certM2 + G ≤
        certNU * G)
    (hKLow :
      certK * G ≤ 25 * certNL)
    (hKHigh :
      25 * certNU < (certK + 1) * G)
    (hScale :
      certS = 10 ^ 10000) :
    (certK : ℝ) ≤
      25 * Real.pi * (10 : ℝ) ^ 10000 ∧
    25 * Real.pi * (10 : ℝ) ^ 10000 <
      (certK : ℝ) + 1 := by

  have hBounds :=
    cert_25pi_bounds_from_witnesses
      hS hG hLow hHigh hKLow hKHigh

  have hScaleR :
      (certS : ℝ) =
        (10 : ℝ) ^ 10000 := by
    exact_mod_cast hScale

  simpa only [hScaleR] using hBounds

/-!
  9. Axiom-Audit

  Dieser Audit prueft die allgemeinen
  Beweisschritte, nicht das noch fehlende
  parameterfreie numerische Zertifikat.
-/

#print axioms runTaylorBlock_eq_arctanLowerLoop
#print axioms runTaylorBlock_add
#print axioms checkTaylorBlock_sound
#print axioms arctanUpperScaled_from_lower
#print axioms cert_25pi_bounds_from_witnesses
#print axioms P10000_zertifiziert_from_witnesses

end Pi10000Cert
