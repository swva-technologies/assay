#!/usr/bin/env bash
#
# Assay - machine-checked cryptographic reference specifications
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
#
# Test of the scheme-repository template: create a repository with
# scripts/new_scheme_repo.sh against this checkout (by path, reusing its
# packages), build it and its known-answer-test executable without warnings,
# run them and the shared gates; then create one pinned by commit and check
# that its lakefile and manifest agree.
#
# Usage (from Assay's root, after `lake build Assay.Kat`): scripts/test_template.sh
set -euo pipefail

root="$(pwd)"
gates="$root/gates"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

scripts/new_scheme_repo.sh Toy "$work/by-path" --path "$root"
mkdir -p "$work/by-path/.lake/packages"
for p in "$root"/.lake/packages/*; do
  ln -s "$(readlink -f "$p")" "$work/by-path/.lake/packages/$(basename "$p")"
done
(
  cd "$work/by-path"
  lake build 2>&1 | tee build.log
  lake build kat 2>&1 | tee -a build.log
  if grep -E '^warning:' build.log; then echo "ERROR: the template builds with warnings"; exit 1; fi
  ./scripts/fetch_kat.sh
  lake exe kat
  lake env lean scripts/HeadlineStatements.lean
  "$gates/check_no_sorry.sh" Toy scripts
  "$gates/check_no_axiom_decls.sh" Toy scripts
  python3 "$gates/audit_hypothesis_consumption.py" Toy scripts
  "$gates/axiom_audit.sh" Toy
  diff <(tail -n +2 CLAUDE.md) <(tail -n +2 AGENTS.md)
)

scripts/new_scheme_repo.sh Toy "$work/by-rev" --rev "$(git rev-parse HEAD)"
(
  cd "$work/by-rev"
  python3 "$gates/check_manifest_drift.py"
  # The inherited pins and the toolchain are the pinned commit's.
  python3 - "$root" <<'PY'
import json, subprocess, sys
root = sys.argv[1]
head = subprocess.run(["git", "-C", root, "show", "HEAD:lake-manifest.json"],
                      capture_output=True, text=True, check=True).stdout
want = {p["name"]: p.get("rev") for p in json.loads(head)["packages"]}
got = {p["name"]: p.get("rev") for p in json.load(open("lake-manifest.json"))["packages"]
       if p["name"] != "assay"}
assert got == want, f"inherited pins differ from the pinned commit's: {got} vs {want}"
PY
  diff lean-toolchain <(git -C "$root" show HEAD:lean-toolchain)
  grep -q "assay-gates.yml@$(git -C "$root" rev-parse HEAD)" .github/workflows/lean4-build.yml
  if grep -rn 'SCHEMENAME\|schemeslug\|schemepackage\|ASSAYREV' .; then
    echo "ERROR: a placeholder was not substituted"; exit 1
  fi
)
# An unknown revision is refused.
if scripts/new_scheme_repo.sh Toy "$work/bad-rev" --rev 0000000000000000000000000000000000000000 2>/dev/null; then
  echo "ERROR: an unknown revision was accepted"; exit 1
fi
echo "OK: the template builds, passes the gates and pins Assay consistently"
