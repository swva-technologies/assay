#!/usr/bin/env bash
#
# Assay - machine-checked cryptographic reference specifications
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
#
# Names describe content, never provenance: a declaration added since BASE may
# not carry a process marker (workstream, phase, audit finding, step or
# session number, temporary marker) in its identifier.
#
# Usage: gates/check_naming.sh BASE   (a commit or ref, e.g. FETCH_HEAD)
set -euo pipefail

if [ "$#" -ne 1 ]; then
  echo "usage: check_naming.sh BASE" >&2
  exit 2
fi
hits="$(git diff -U0 "$1" -- '*.lean' \
  | grep -E '^\+\s*(private |protected |noncomputable |@\[[^]]*\] )*(def|theorem|structure|class|instance|abbrev|lemma|inductive) ' \
  | grep -iE 'workstream|\bws[0-9_a-z]*|\bwu[0-9_a-z]*|\bphase[0-9_]|audit|\bf[0-9]{2}\b|\bstep[0-9]|\btmp\b|\btodo\b|\bfixme\b|claude_|session_' || true)"
if [ -n "$hits" ]; then
  echo "ERROR: new declarations with process-marker names:"
  printf '%s\n' "$hits"
  exit 1
fi
echo "OK: no process-marker names among declarations added since $1"
