import MachinBounds
import Data
import Mathlib.Tactic

namespace Pi10000Cert

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-!
  Pi10000Cert

  Rueckwaerts laufende Taylor-Blockpruefung.

  Ziele:
  - Originale Machin-Rekursion erhalten
  - Berechnung in Teilbloecke zerlegen
  - Blockverkettung formal beweisen
  - Kein native_decide
  - Keine unbelegten Beweisschritte

  Dies ist die isolierte Testfassung der
  Zertifikatsarchitektur.

  Die numerischen Hauptzertifikate werden
  nach erfolgreicher Kompilierung angebunden.
-/

/-!
  1. Exakter Taylor-Einzelschritt
-/

abbrev taylorStep
    (x scale i acc : ℕ) : ℕ :=
  let evenTerm :=
    arctanTerm x scale (2 * i)
  let oddTerm :=
    arctanTerm x scale (2 * i + 1)
  acc + (evenTerm - (oddTerm + 1))

/-!
  2. Rueckwaerts laufende Blockfunktion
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
  4. Zerlegung eines Gesamtlaufs

  Der erste Block verarbeitet s1 Schritte.
  Der zweite Block verarbeitet s2 Schritte.

  Voraussetzung:
    s1 + s2 <= rem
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
            ih i
              (taylorStep x scale i acc)
              hk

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
  5. Datenstruktur eines Taylor-Blocks
-/

structure TaylorBlock where
  x : ℕ
  scale : ℕ
  startRem : ℕ
  steps : ℕ
  startValue : ℕ
  endValue : ℕ

/-!
  6. Gueltigkeitsbedingung
-/

abbrev ValidTaylorBlock
    (b : TaylorBlock) : Prop :=
  b.steps ≤ b.startRem ∧
  runTaylorBlock
    b.x
    b.scale
    b.startRem
    b.steps
    b.startValue =
      b.endValue

/-!
  7. Boolescher Block-Checker
-/

def checkTaylorBlock
    (b : TaylorBlock) : Bool :=
  decide (b.steps ≤ b.startRem) &&
  decide (
    runTaylorBlock
      b.x
      b.scale
      b.startRem
      b.steps
      b.startValue =
        b.endValue
  )

/-!
  8. Soundness des Checkers
-/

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
  9. Gueltige Blockkette

  Eine Kette besitzt:
  - gleiche Taylor-Parameter
  - gueltige Einzelbloecke
  - passende Zwischenwerte
  - passende Restindizes
  - eine begrenzte Gesamtschrittzahl
-/

inductive ValidChain (x scale : ℕ) :
    ℕ → ℕ → ℕ → ℕ →
    List TaylorBlock → Prop

  | nil (rem val : ℕ) :
      ValidChain x scale
        rem 0 val val []

  | cons
      (b : TaylorBlock)
      (bs : List TaylorBlock)
      (tailSteps endVal : ℕ)
      (hx : b.x = x)
      (hs : b.scale = scale)
      (hv : ValidTaylorBlock b)
      (ht :
        ValidChain x scale
          (b.startRem - b.steps)
          tailSteps
          b.endValue
          endVal
          bs)
      (hbound :
        b.steps + tailSteps ≤ b.startRem) :
      ValidChain x scale
        b.startRem
        (b.steps + tailSteps)
        b.startValue
        endVal
        (b :: bs)

/-!
  10. Kettenbeweis

  Eine gueltige Kette beweist die
  entsprechende gesamte Blockberechnung.
-/

theorem ValidChain.to_runTaylorBlock
    {x scale rem steps startVal endVal : ℕ}
    {bs : List TaylorBlock}
    (h :
      ValidChain x scale
        rem steps startVal endVal bs) :
    runTaylorBlock
      x scale rem steps startVal =
        endVal := by

  induction h with

  | nil rem val =>
      simp [runTaylorBlock]

  | cons b bs tailSteps endVal
      hx hs hv ht hbound ih =>

      rcases hv with ⟨hsteps, hrun⟩

      have hsplit :
          runTaylorBlock
            b.x b.scale b.startRem
            (b.steps + tailSteps)
            b.startValue =
          runTaylorBlock
            b.x b.scale
            (b.startRem - b.steps)
            tailSteps
            (runTaylorBlock
              b.x b.scale
              b.startRem
              b.steps
              b.startValue) := by
        exact runTaylorBlock_add
          b.x b.scale
          b.startRem
          b.steps
          tailSteps
          b.startValue
          hbound

      rw [← hx, ← hs]

      rw [hsplit]

      rw [hrun]

      simpa only [hx, hs] using ih

/-!
  11. Verbindung zur Originalfunktion

  Eine vollstaendige Kette von m
  Schritten beweist das Ergebnis von
  arctanLowerLoop.
-/

theorem ValidChain.to_arctanLowerLoop
    {x scale m endVal : ℕ}
    {bs : List TaylorBlock}
    (h :
      ValidChain x scale
        m m 0 endVal bs) :
    arctanLowerLoop x scale m 0 =
      endVal := by

  have hrun :
      runTaylorBlock x scale m m 0 =
        endVal :=
    h.to_runTaylorBlock

  rw [runTaylorBlock_eq_arctanLowerLoop] at hrun

  exact hrun

/-!
  12. Verbindung zu arctanLowerScaled
-/

theorem ValidChain.to_arctanLowerScaled
    {x scale m endVal : ℕ}
    {bs : List TaylorBlock}
    (h :
      ValidChain x scale
        m m 0 endVal bs) :
    arctanLowerScaled x scale m =
      endVal := by

  unfold arctanLowerScaled

  exact h.to_arctanLowerLoop

/-!
  13. Symbolische obere Taylor-Schranke

  Verwendet ausschliesslich die bereits
  vorhandene Definition aus MachinBounds.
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
  14. Axiom-Audit
-/

#print axioms runTaylorBlock_eq_arctanLowerLoop

#print axioms runTaylorBlock_add

#print axioms checkTaylorBlock_sound

#print axioms ValidChain.to_runTaylorBlock

#print axioms ValidChain.to_arctanLowerLoop

#print axioms ValidChain.to_arctanLowerScaled

#print axioms arctanUpperScaled_from_lower

end Pi10000Cert
