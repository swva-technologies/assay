#!/usr/bin/env bash
#
# Assay - machine-checked cryptographic reference specifications
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
#
# No `axiom` declarations: hardness and cryptographic assumptions are
# Prop-valued hypotheses. Matches a declaration (an identifier followed by
# binders or a type), so the word in a docstring does not count.
#
# Usage: gates/check_no_axiom_decls.sh DIR [DIR ...]
set -euo pipefail

if [ "$#" -eq 0 ]; then
  echo "usage: check_no_axiom_decls.sh DIR [DIR ...]" >&2
  exit 2
fi
if grep -Prn "^\s*(private\s+|protected\s+)?axiom\s+\S+\s*[\[({:]" "$@" --include="*.lean"; then
  echo "ERROR: axiom declaration found in source files"
  exit 1
fi
echo "OK: no axiom declarations in $*"
