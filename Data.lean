import Mathlib
import MachinBounds

namespace Pi10000Cert

/--
Anzahl der Taylor-Paare fuer arctan(1/5).
-/
def certM1 : ℕ := 3590

/--
Anzahl der Taylor-Paare fuer arctan(1/239).
-/
def certM2 : ℕ := 1060

/--
Dezimalskalierung fuer 10000 Nachkommastellen.
-/
def certS : ℕ :=
  10 ^ 10000

/--
Zehn zusaetzliche Schutzstellen.
-/
def certG : ℕ :=
  10 ^ 10

/--
Interne Skalierung mit insgesamt
zwanzig Schutzstellen.
-/
def certScale : ℕ :=
  (certS * certG) * certG

/--
Untere Machin-Schranke.
-/
def certRawLow : ℕ :=
  16 * arctanLowerScaled 5 certScale certM1 -
  4 * arctanUpperScaled 239 certScale certM2

/--
Obere Machin-Schranke.
-/
def certRawHigh : ℕ :=
  16 * arctanUpperScaled 5 certScale certM1 -
  4 * arctanLowerScaled 239 certScale certM2 +
  certG

/--
Untere ganzzahlige Pi-Schranke.
-/
def certNL : ℕ :=
  certRawLow / certG

/--
Obere ganzzahlige Pi-Schranke.
-/
def certNU : ℕ :=
  (certRawHigh + certG - 1) / certG

/--
Ganzzahliger Anteil der skalierten Pi-Schranke.
-/
def certPiDigits : ℕ :=
  certNL / certG

/--
Zertifikatskandidat fuer
floor(25 * pi * 10^10000).
-/
def certK : ℕ :=
  (25 * certNL) / certG

end Pi10000Cert
