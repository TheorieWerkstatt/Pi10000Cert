import MachinBounds
import Data
import Mathlib.Data.Real.Archimedean

namespace Pi10000Cert

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

private def G : ℕ := 10000000000

/-!
  Blockweise Zertifikatsprüfung.

  Jeder Block beschreibt einen Abschnitt
  der bestehenden arctanLowerLoop-Rekursion.
-/

structure TaylorBlock where
  x : ℕ
  scale : ℕ
  remaining : ℕ
  steps : ℕ
  startValue : ℕ
  endValue : ℕ

/--
Fuehrt einen begrenzten Abschnitt
der bestehenden Taylor-Rekursion aus.
-/
def runTaylorBlock
    (x scale : ℕ) :
    ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | 0, _, acc => acc
  | i + 1, steps + 1, acc =>
      let evenTerm :=
        arctanTerm x scale (2 * i)
      let oddTerm :=
        arctanTerm x scale (2 * i + 1)
      runTaylorBlock x scale i steps
        (acc + (evenTerm - (oddTerm + 1)))

/--
Prueft einen einzelnen Block.
-/
def checkTaylorBlock (b : TaylorBlock) : Bool :=
  decide (
    runTaylorBlock
      b.x
      b.scale
      b.remaining
      b.steps
      b.startValue =
    b.endValue
  )

/--
Mathematische Gueltigkeitsbedingung.
-/
def ValidTaylorBlock (b : TaylorBlock) : Prop :=
  runTaylorBlock
    b.x
    b.scale
    b.remaining
    b.steps
    b.startValue =
  b.endValue

/--
Allgemeiner Korrektheitssatz.

Dieser Satz benoetigt keine Auswertung
der gesamten Taylor-Reihe.
-/
theorem checkTaylorBlock_sound
    (b : TaylorBlock)
    (h : checkTaylorBlock b = true) :
    ValidTaylorBlock b := by
  exact of_decide_eq_true h

/--
Zwei aufeinanderfolgende Bloecke
muessen denselben Uebergangswert besitzen.
-/
def BlocksConnected
    (a b : TaylorBlock) : Prop :=
  a.x = b.x ∧
  a.scale = b.scale ∧
  a.endValue = b.startValue ∧
  b.remaining + b.steps = a.remaining

/--
Der zweite Block beginnt exakt dort,
wo der erste endet.
-/
theorem connected_start
    (a b : TaylorBlock)
    (h : BlocksConnected a b) :
    a.endValue = b.startValue := by
  exact h.2.2.1

/-!
  Axiom-Audit des allgemeinen Checkers.
-/

#print axioms checkTaylorBlock_sound
#print axioms connected_start

end Pi10000Cert
