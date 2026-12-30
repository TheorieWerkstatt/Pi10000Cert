set -euo pipefail

lake build Pi10000Cert 2>&1 | tee final-build.log

lake env lean AuditP10000.lean 2>&1 | tee axiom-audit.log

if grep -E 'sorryAx|Lean\.ofReduceBool' axiom-audit.log; then
    echo "FEHLER: Unerwünschte Axiom-Abhängigkeit"
    exit 1
fi

echo "Build und grundlegender Axiom-Audit erfolgreich"
