#!/usr/bin/env bash
set -euo pipefail

# Im Hauptverzeichnis des Pi10000Cert-Projekts ausfuehren.
if [[ ! -f lakefile.toml || ! -f lean-toolchain ]]; then
  echo 'FEHLER: lakefile.toml oder lean-toolchain fehlt. Bitte im Projekt-Hauptverzeichnis starten.' >&2
  exit 1
fi
if ! command -v lake >/dev/null 2>&1; then
  echo 'FEHLER: lake wurde nicht gefunden. Lean/elan muss installiert und im PATH sein.' >&2
  exit 1
fi

# Vorhandenes Manifest sichern, statt es unwiederbringlich zu loeschen.
if [[ -f lake-manifest.json ]]; then
  cp lake-manifest.json lake-manifest.json.bak
fi
rm -f lake-manifest.json
lake update
if [[ ! -s lake-manifest.json ]]; then
  echo 'FEHLER: Lake hat keine gueltige Manifestdatei erzeugt.' >&2
  exit 1
fi
echo 'Fertig: lake-manifest.json wurde durch lake update erzeugt.'
echo 'Die neue lake-manifest.json bitte ins GitHub-Repository uebernehmen.'
