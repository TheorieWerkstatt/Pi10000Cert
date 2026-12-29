import MachinBounds
import Data
import Mathlib.Tactic

namespace Pi10000Cert

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-!
  Chunk-Zertifikatsarchitektur.

  Die Originaldefinitionen in MachinBounds.lean
  bleiben unveraendert.

  Dieser erste Test prueft:
  1. Exakte Taylor-Einzelschritte
  2. Rueckwaerts laufende Blockberechnung
  3. Zerlegung eines Gesamtlaufs
  4. Verkettung gueltiger Bloecke
  5. Axiom-Status

  Die numerischen Hauptzertifikate werden
  erst nach erfolgreichem Test angebunden.
-/

/-- Exakter Schritt aus arctanLowerLoop. -/
abbrev taylorStep
    (x scale i acc : ℕ) : ℕ :=
  let evenTerm :=
    arctanTerm x scale (2 * i)
  let oddTerm :=
    arctanTerm x scale (2 * i + 1)
  acc + (evenTerm - (oddTerm + 1))

/-- Fuehrt eine begrenzte Anzahl Schritte rueckwaerts aus. -/
def runTaylorBlock
    (x scale : ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | 0, _ + 1, acc => acc
  | i + 1, s + 1, acc =>
      runTaylorBlock x scale i s
        (taylorStep x scale i acc)

/-- Exakte Uebereinstimmung mit der Originalrekursion. -/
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

/-- Zerlegung in zwei aufeinanderfolgende Bloecke. -/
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
      have hrem : 0 < rem := by omega
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
        (Nat.ne_of_gt hrem)
      have hk : k + s2 ≤ i := by omega
      change
        runTaylorBlock x scale i (k + s2)
          (taylorStep x scale i acc) =
        runTaylorBlock x scale
          (i + 1 - (k + 1)) s2
          (runTaylorBlock x scale i k
            (taylorStep x scale i acc))
      simpa only [Nat.succ_eq_add_one,
        Nat.add_sub_add_right] using
        ih i (taylorStep x scale i acc) hk

/-- Ein zertifizierbarer Taylor-Block. -/
structure TaylorBlock where
  x : ℕ
  scale : ℕ
  startRem : ℕ
  steps : ℕ
  startValue : ℕ
  endValue : ℕ

/-- Gueltigkeit eines Blocks. -/
abbrev ValidTaylorBlock
    (b : TaylorBlock) : Prop :=
  b.steps ≤ b.startRem ∧
  runTaylorBlock
    b.x b.scale b.startRem
    b.steps b.startValue = b.endValue

/-- Boolescher Checker ohne native_decide. -/
def checkTaylorBlock
    (b : TaylorBlock) : Bool :=
  decide (b.steps ≤ b.startRem) &&
  decide (
    runTaylorBlock
      b.x b.scale b.startRem
      b.steps b.startValue = b.endValue
  )

/-- Soundness des Checkers. -/
theorem checkTaylorBlock_sound
    (b : TaylorBlock)
    (h : checkTaylorBlock b = true) :
    ValidTaylorBlock b := by
  unfold checkTaylorBlock at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/--
  Kette mit expliziter Schrittzahl.

  Die Konstruktoren stellen sicher:
  - gleiche Parameter
  - gueltige Einzelbloecke
  - passende Akkumulatoren
  - vollstaendige Schrittzerlegung
-/
inductive ValidChain (x scale : ℕ) :
    ℕ → ℕ → ℕ → ℕ →
    List TaylorBlock → Prop
  | nil (rem val : ℕ) :
      ValidChain x scale rem 0 val val []
  | cons
      (b : TaylorBlock)
      (bs : List TaylorBlock)
      (tailSteps endVal : ℕ)
      (hx : b.x = x)
      (hs : b.scale = scale)
      (hv : ValidTaylorBlock b)
      (ht : ValidChain x scale
        (b.startRem - b.steps)
        tailSteps b.endValue endVal bs)
      (hbound : b.steps + tailSteps ≤ b.startRem) :
      ValidChain x scale
        b.startRem
        (b.steps + tailSteps)
        b.startValue endVal (b :: bs)

/-- Eine gueltige Kette beweist ihren Gesamtlauf. -/
theorem ValidChain.to_runTaylorBlock
    {x scale rem steps startVal endVal : ℕ}
    {bs : List TaylorBlock}
    (h : ValidChain x scale
      rem steps startVal endVal bs) :
    runTaylorBlock x scale rem steps startVal =
      endVal := by
  induction h with
  | nil rem val =>
      rfl
  | cons b bs tailSteps endVal hx hs hv ht hbound ih =>
      rcases hv with ⟨hsteps, hrun⟩
      subst hx
      subst hs
      rw [runTaylorBlock_add
        x scale b.startRem b.steps
        tailSteps b.startValue hbound]
      rw [hrun]
      exact ih

/--
  Eine vollstaendige Kette beweist
  die Originalberechnung.
-/
theorem ValidChain.to_arctanLowerLoop
    {x scale m endVal : ℕ}
    {bs : List TaylorBlock}
    (h : ValidChain x scale
      m m 0 endVal bs) :
    arctanLowerLoop x scale m 0 =
      endVal := by
  rw [← runTaylorBlock_eq_arctanLowerLoop]
  exact h.to_runTaylorBlock

/-!
  Axiom-Audit.
-/

#print axioms runTaylorBlock_eq_arctanLowerLoop
#print axioms runTaylorBlock_add
#print axioms checkTaylorBlock_sound
#print axioms ValidChain.to_runTaylorBlock
#print axioms ValidChain.to_arctanLowerLoop

end Pi10000Cert
