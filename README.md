Pi10000Cert

[![DOI](https://zenodo.org/badge/github/1516847663.svg)](https://doi.org/10.5281/zenodo.25765910)

Formale Verifikation der ersten 10.000 Nachkommastellen von π sowie der exakten rationalen Approximation \(P_{10000} = \frac{\lfloor 25\pi \cdot 10^{10000} \rfloor}{10^{10000}}\) in Lean 4 (v4.14.0) und Mathlib.

Bewiesene Haupttheoreme

Alle öffentlichen Hauptergebnisse befinden sich im Namespace Pi10000Cert (exportiert über Bridge.lean und Pi10000Cert.lean):

Theorem / Definition	Datei	Mathematische Aussage
pi_eq_machin
	MachinBounds.lean	\(\pi = 16 \arctan\!\left(\frac{1}{5}\right) - 4 \arctan\!\left(\frac{1}{239}\right)\)
machin_pi_bounds_gen
	MachinBounds.lean	Allgemeine rationale Einschließung \(\frac{N_L}{S \cdot G} \le \pi \le \frac{N_U}{S \cdot G}\) über skalierte Ganzzahl-Taylorreihen
main_pi_10000_digits
	Bridge.lean	\(\lfloor \pi \cdot 10^{10000} \rfloor = \text{certPiDigits}\)
main_25pi_bounds
	Bridge.lean	K ≤ 25π ⋅ 10¹⁰⁰⁰⁰ < K + 1 mit konkretem K = certK
main_25pi_floor
	Bridge.lean	\(\lfloor 25\pi \cdot 10^{10000} \rfloor = K\)
main_P_10000_certified
	Bridge.lean	\(P_{10000} = \frac{\lfloor 25\pi \cdot 10^{10000} \rfloor}{10^{10000}} = \frac{K}{10^{10000}}\)
piDigit k
	Bridge.lean	Extrahiert die k-te Nachkommastelle von π für 1 ≤ k ≤ 10000


Projektstruktur

• MachinBounds.lean — Analytischer Kern: Beweis der Machin-Identität, des Leibniz-Restglieds über den Mittelwertsatz (exists_deriv_eq_slope) sowie der ganzzahligen Abrundungs- und Aufrundungsschranken.
• generate_bounds.py — Python-Generator zur Berechnung der 10.000-stelligen Schranken (\(N_L, N_U, \text{certPiDigits}, K\)) in 100-stelligen Horner-Blöcken sowie zur Erzeugung von Data.lean und Certificate.lean.
• Data.lean — Konkrete Zertifikatskonstanten (certS, certNL, certNU, certPiDigits, certK).
• Certificate.lean — Verknüpfung der konkreten Ganzzahlvergleiche mit den analytischen Schranken zu den exakten Floor- und Intervalltheoremen.
• Bridge.lean — Öffentliche API mit den zentralen Zertifikatstheoremen.
• Pi10000Cert.lean — Gesamtimport des Projekts.

Axiom-Audit & Vertrauensbasis

• Analytischer Kern (MachinBounds.lean): Hängt ausschließlich von den drei klassischen Standard-Axiomen von Lean 4 ab:
	• propext
	• Classical.choice
	• Quot.sound
• Zertifikatsprüfung (Certificate.lean / Bridge.lean): Verwendet native_decide für die 10.000-stelligen Ganzzahl-Ungleichungen (h_low_cert, h_high_cert, h_D_low, h_D_high, h_K_low, h_K_high). Entsprechend weist #print axioms Pi10000Cert.P_10000_eq_certK zusätzlich das Compiler-Reduktionsaxiom aus:
	• Lean.ofReduceBool (bzw. Lean.trustCompiler)
