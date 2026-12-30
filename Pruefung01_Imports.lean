import Bridge
import MachinBounds
import Data

-- Tatsächlich importierte Deklarationen und ihre Signaturen.
#check Pi10000Cert.machin_pi_bounds
#check Pi10000Cert.machin_pi_bounds_gen
#check Pi10000Cert.zertifikat_festkomma
#check Pi10000Cert.certS
#check Pi10000Cert.certNL
#check Pi10000Cert.certNU
#check Pi10000Cert.certK

-- Bereits durch die Basisimports sichtbar: keine erneute Deklaration.
#check Pi10000Cert.P10000_zertifiziert
#check Pi10000Cert.floor_25pi_exact
#check Pi10000Cert.P_10000_eq_certK
#print axioms Pi10000Cert.P10000_zertifiziert
#print axioms Pi10000Cert.floor_25pi_exact
#print axioms Pi10000Cert.P_10000_eq_certK
