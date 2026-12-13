#!/usr/bin/env bash
#
# Assay - machine-checked cryptographic reference specifications
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
#
# Fast pre-filter for `sorry` outside comments and docstrings: strips nested
# block comments and line comments, then looks for `sorry` as a whole word.
# The axiom audit is the definitive check.
#
# Usage: gates/check_no_sorry.sh DIR [DIR ...]
set -euo pipefail

if [ "$#" -eq 0 ]; then
  echo "usage: check_no_sorry.sh DIR [DIR ...]" >&2
  exit 2
fi
fail=0
while IFS= read -r -d '' f; do
  hits="$(perl -0777 -pe 's{(\/\-(?:[^\/\-]++|\-(?!\/)|\/(?!\-)|(?1))*+\-\/)}{}sg; s{--[^\n]*}{}g' "$f" \
    | grep -Pn '(^|[^A-Za-z0-9_])sorry([^A-Za-z0-9_]|$)' || true)"
  if [ -n "$hits" ]; then
    echo "ERROR: sorry found in $f (outside comments and docstrings):"
    printf '%s\n' "$hits" | sed 's/^/  /'
    fail=1
  fi
done < <(find "$@" -name '*.lean' -print0)
if [ "$fail" -ne 0 ]; then
  exit 1
fi
echo "OK: no sorry in $*"
