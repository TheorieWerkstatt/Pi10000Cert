import MachinBlocks
import Data
import ScaleBinary

namespace Pi10000Cert

/-- Certified numerical endpoints are supplied by the generated block certificates.
    This module deliberately contains no unverified numerical theorem. -/
def machinScale : ℕ := (certS * 10 ^ 10) * 10 ^ 10

def machinAL : ℕ :=
  16 * arctanLowerScaled 5 machinScale certM1 -
  4 * arctanUpperScaled 239 machinScale certM2

def machinAU : ℕ :=
  16 * arctanUpperScaled 5 machinScale certM1 -
  4 * arctanLowerScaled 239 machinScale certM2 + 10 ^ 10

end Pi10000Cert
