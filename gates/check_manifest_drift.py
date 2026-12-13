#!/usr/bin/env python3
#
# Assay - machine-checked cryptographic reference specifications
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
#
"""
check_manifest_drift.py - the lakefile's pins and the manifest agree.

Every direct git requirement of `lakefile.lean`, in either form

    require "scope" / "name" @ git "<40-hex>"
    require name from git "<url>" @ "<40-hex>"

must name a package of `lake-manifest.json` at the same revision. A pin bumped
in the lakefile without `lake update` would otherwise build against whatever
the cache holds. Transitive packages are pinned by their own lakefiles and are
not checked here.

Usage (from the repository root): python3 gates/check_manifest_drift.py
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

SCOPED = re.compile(r'^\s*require\s+"[^"]+"\s*/\s*"([^"]+)"\s*@\s*git\s+"([a-f0-9]{40})"')
PLAIN = re.compile(r'^\s*require\s+([A-Za-z0-9_]+)\s+from\s+git\s+"[^"]+"\s*@\s*"([a-f0-9]{40})"')


def main() -> int:
    lakefile = Path("lakefile.lean")
    manifest = Path("lake-manifest.json")
    if not lakefile.is_file() or not manifest.is_file():
        print("error: run from a repository root with lakefile.lean and lake-manifest.json",
              file=sys.stderr)
        return 2
    try:
        packages = json.loads(manifest.read_text(encoding="utf-8")).get("packages", [])
    except json.JSONDecodeError as e:
        print(f"error: lake-manifest.json is not valid JSON ({e}); run `lake update`",
              file=sys.stderr)
        return 2
    revs = {p.get("name"): p.get("rev") for p in packages}
    requires = []
    for line in lakefile.read_text(encoding="utf-8").splitlines():
        m = SCOPED.match(line) or PLAIN.match(line)
        if m:
            requires.append((m.group(1), m.group(2)))
    if not requires:
        print("error: no direct git-pinned requires found in lakefile.lean", file=sys.stderr)
        return 1
    fail = False
    for name, rev in requires:
        if name not in revs:
            print(f"ERROR: lakefile.lean requires '{name}', which lake-manifest.json lacks "
                  f"(run `lake update {name}`)")
            fail = True
        elif revs[name] != rev:
            print(f"ERROR: lake-manifest.json drift for {name}: lakefile pins {rev}, "
                  f"manifest has {revs[name]} (run `lake update {name}`)")
            fail = True
    if fail:
        return 1
    print(f"OK: {len(requires)} direct require(s) match lake-manifest.json")
    return 0


if __name__ == "__main__":
    sys.exit(main())
