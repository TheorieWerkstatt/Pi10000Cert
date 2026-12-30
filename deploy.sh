#!/bin/bash

# Status der Änderungen anzeigen
git status

# Alle geänderten und neuen Dateien hinzufügen
git add .

# Änderungen mit Commit-Nachricht speichern
git commit -m "Finalize Lean 4 Pi10000 certificate"

# Änderungen auf den main-Branch bei GitHub hochladen
git push origin main
