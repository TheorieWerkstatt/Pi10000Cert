# Pi10000Cert

Lean 4 / Mathlib project for a proposed 10,000-digit pi certificate.

**Status: incomplete and not independently compiled.** `MachinBounds.lean` is a historical reference from P10000.txt, not the newer verified replacement posted in chat. `Certificate.lean` is a placeholder; `Data.lean` is generated locally. The supplied generator does not yet generate Certificate.lean. Do not claim a successful proof until CI passes and axioms are audited.

Run `lake update`, `lake exe cache get`, `python3 scripts/generate_bounds.py 10000`, then `lake build Pi10000Cert` after the modules have been reconciled.
