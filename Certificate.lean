import MachinBounds
import Data

namespace Pi10000Cert

/-- Untere Ganzzahlbedingung für 25π. -/
theorem h_K_low :
    certK * 10000000000 ≤ 25 * certNL := by
  native_decide

/-- Obere Ganzzahlbedingung für 25π. -/
theorem h_K_high :
    25 * certNU <
      (certK + 1) * 10000000000 := by
  native_decide

end Pi10000Cert
