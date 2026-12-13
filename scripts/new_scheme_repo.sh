#!/usr/bin/env bash
#
# Assay - machine-checked cryptographic reference specifications
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
#
# Create a scheme repository from template/ (this checkout's), with the toolchain,
# setup script and dependency pins of the Assay commit it pins: the Lean library NAME (also its namespace), the
# package assay-<slug>, Assay pinned at a commit, and a lake-manifest.json that matches it, so
# the new repository builds without `lake update`.
#
# Usage (from Assay's root):
#   scripts/new_scheme_repo.sh NAME DEST [--rev COMMIT | --path DIR]
#
#   NAME   the Lean library and namespace, e.g. FAEST
#   DEST   the directory to create (must not exist)
#   --rev  pin Assay at COMMIT (default: this checkout's HEAD)
#   --path require this Assay checkout by path instead (for testing the template)
set -euo pipefail

usage() { echo "usage: $0 NAME DEST [--rev COMMIT | --path DIR]" >&2; exit 2; }
[ "$#" -ge 2 ] || usage
name="$1"; dest="$2"; shift 2
mode=rev; rev="$(git rev-parse HEAD)"; path=""
while [ "$#" -gt 0 ]; do
  case "$1" in
    --rev) [ "$#" -ge 2 ] || usage; rev="$2"; shift 2 ;;
    --path) [ "$#" -ge 2 ] || usage; mode=path; path="$(cd "$2" && pwd)"; shift 2 ;;
    *) usage ;;
  esac
done
if ! [[ "$name" =~ ^[A-Z][A-Za-z0-9]*$ ]]; then
  echo "error: NAME must be a Lean module root such as FAEST or SDitH" >&2; exit 2
fi
if [ "$mode" = rev ] && ! [[ "$rev" =~ ^[0-9a-f]{40}$ ]]; then
  echo "error: --rev must be a full commit hash" >&2; exit 2
fi
if [ -e "$dest" ]; then echo "error: $dest exists" >&2; exit 2; fi
lower="$(printf '%s' "$name" | tr '[:upper:]' '[:lower:]')"
slug="assay-$lower"                                  # repository name, e.g. assay-faest
pkg="assay$(printf '%s' "${lower:0:1}" | tr '[:lower:]' '[:upper:]')${lower:1}"   # Lake package, e.g. assayFaest
root="$(cd "$(dirname "$0")/.." && pwd)"

# The pinned Assay's own toolchain, setup script and manifest, so the new repository locks
# the dependency graph of the commit it pins: read from that commit (--rev) or from the
# checkout it requires (--path).
src="$(mktemp -d)"
trap 'rm -rf "$src"' EXIT
for f in lean-toolchain lake-manifest.json scripts/setup_lean_env.sh; do
  mkdir -p "$src/$(dirname "$f")"
  if [ "$mode" = rev ]; then
    if ! git -C "$root" show "$rev:$f" > "$src/$f" 2>/dev/null; then
      echo "error: $rev is not a commit of this checkout with $f (fetch it first)" >&2; exit 2
    fi
  else
    cp "$path/$f" "$src/$f"
  fi
done

mkdir -p "$dest"
cp -R "$root/template/." "$dest/"
mv "$dest/SCHEMENAME" "$dest/$name"
mv "$dest/SCHEMENAME.lean" "$dest/$name.lean"
cp "$src/lean-toolchain" "$dest/lean-toolchain"
cp "$src/scripts/setup_lean_env.sh" "$dest/scripts/setup_lean_env.sh"
chmod +x "$dest/scripts/setup_lean_env.sh"
find "$dest" -type f \( -name '*.lean' -o -name '*.md' -o -name '*.yml' -o -name '*.sh' \) \
  -exec sed -i -e "s/SCHEMENAME/$name/g" -e "s/schemepackage/$pkg/g" -e "s/schemeslug/$slug/g" -e "s/ASSAYREV/$rev/g" {} +

if [ "$mode" = path ]; then
  sed -i "s|^require assay from git .*|require assay from \"$path\"|" "$dest/lakefile.lean"
fi

python3 - "$src/lake-manifest.json" "$dest/lake-manifest.json" "$pkg" "$mode" "$rev" "$path" <<'PY'
import json, sys
src, out, pkg, mode, rev, path = sys.argv[1:]
m = json.load(open(src))
packages = [dict(p, inherited=True) for p in m["packages"]]
if mode == "path":
    assay = {"type": "path", "scope": "", "name": "assay", "manifestFile": "lake-manifest.json",
             "inherited": False, "dir": path, "configFile": "lakefile.lean"}
else:
    assay = {"url": "https://github.com/swva-technologies/assay", "type": "git", "subDir": None,
             "scope": "", "rev": rev, "name": "assay", "manifestFile": "lake-manifest.json",
             "inputRev": rev, "inherited": False, "configFile": "lakefile.lean"}
m["name"] = pkg
m["packages"] = [assay] + packages
json.dump(m, open(out, "w"), indent=1)
open(out, "a").write("\n")
PY

if [ "$mode" = path ]; then at="$path"; else at="$rev"; fi
echo "created $dest ($slug, library $name, Assay at $at)"
