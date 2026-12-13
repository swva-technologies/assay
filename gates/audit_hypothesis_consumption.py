#!/usr/bin/env python3
#
# Assay - machine-checked cryptographic reference specifications
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
#
"""
audit_hypothesis_consumption.py - flag theorems that ignore a hypothesis.

A theorem whose proof never uses one of its named hypotheses usually states
less than it appears to: the hypothesis is decoration, and a reader who trusts
the statement is misled. This gate parses the Lean theorem and lemma
declarations under the given source directories, extracts their explicit
binders, and checks that each non-underscored hypothesis name occurs after its
binder (in a later binder, the conclusion or the proof body).

Tactics that consume hypotheses by type (`omega`, `simp`, `decide`, `aesop`,
`assumption`, ...) short-circuit the check for that theorem. Underscored names
(`_hFoo`) are exempt by Lean's convention for intentionally unused bindings.

Exceptions go in an allow file, one per line: `<file suffix> <theorem name>`,
followed by `#` and the justification. Blank lines and lines starting with `#`
are ignored.

Usage (from the repository root):

    python3 gates/audit_hypothesis_consumption.py [--allow FILE] DIR [DIR ...]

Output: `<file>:<line>: theorem '<name>': hypothesis '<hyp>' not consumed`.
Exit code 1 on any finding, 2 on a missing directory or allow file.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path.cwd()

# Tactics that consume hypotheses by type (not by name). When any of these
# appears in the proof body, unused hypotheses cannot be detected reliably, so
# the theorem is skipped. Adding a tactic only weakens detection on theorems
# that use it; a missing one only causes false positives.
HYPOTHESIS_CONSUMING_TACTICS = frozenset({
    "omega", "linarith", "nlinarith", "polyrith",
    "simp", "simp_all", "simp_arith", "simp_rw", "simpa",
    "decide", "decide!",
    "assumption",
    "aesop", "tauto",
    "field_simp", "ring", "ring_nf", "noncomm_ring", "abel", "abel_nf",
    "exact?", "apply?", "hint", "search_proof",
    "fin_cases", "interval_cases",
    "linear_combination",
    # `rfl` and `trivial` are deliberately absent: a proof of just `rfl` with
    # an unused hypothesis does ignore it.
})

# (file suffix, theorem name) pairs exempted by the allow file.
ALLOW_LIST: set[tuple[str, str]] = set()


def read_allow_file(path: Path) -> set[tuple[str, str]]:
    """Read `<file suffix> <theorem name> # justification` lines."""
    entries: set[tuple[str, str]] = set()
    for raw in path.read_text(encoding="utf-8").splitlines():
        line = raw.split("#", 1)[0].strip()
        if not line:
            continue
        parts = line.split()
        if len(parts) != 2:
            raise ValueError(f"{path}: malformed allow entry: {raw!r}")
        entries.add((parts[0], parts[1]))
    return entries


def strip_comments(src: str) -> str:
    """Remove Lean block comments (recursively nested `/- ... -/`,
    `/-! ... -/`, `/-- ... -/`) and line comments (`-- ...`), preserving
    line numbers by replacing each removed character with a space.
    Strings (`"..."`) are preserved verbatim."""
    out: list[str] = []
    n = len(src)
    i = 0
    block_depth = 0
    in_line_comment = False
    in_string = False
    while i < n:
        c = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if in_string:
            out.append(c)
            if c == '"' and (i == 0 or src[i - 1] != "\\"):
                in_string = False
            i += 1
            continue
        if in_line_comment:
            if c == "\n":
                in_line_comment = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue
        if block_depth > 0:
            if c == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
                continue
            if c == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
                continue
            out.append(" " if c != "\n" else "\n")
            i += 1
            continue
        # Top-level (not in any comment / string).
        if c == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue
        if c == "-" and nxt == "-":
            in_line_comment = True
            out.append("  ")
            i += 2
            continue
        if c == '"':
            in_string = True
        out.append(c)
        i += 1
    return "".join(out)


# Top-level keywords that begin a new declaration. When found at the
# start of a line, they end the previous declaration's text region.
TOPLEVEL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|"
    r"partial\s+|unsafe\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|class|instance|axiom|"
    r"inductive|opaque|example|namespace|end|section|import|open|"
    r"variable|set_option|attribute|deriving|export|notation|"
    r"infix|infixl|infixr|prefix|postfix|macro|elab|syntax)\b",
    re.MULTILINE,
)

# A theorem/lemma declaration start. Captures keyword + name.
DECL_START_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|"
    r"partial\s+|unsafe\s+)*"
    r"(theorem|lemma)\s+([A-Za-z_][A-Za-z_0-9.\']*)",
    re.MULTILINE,
)

# Identifier pattern for hypothesis names.
IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z_0-9\']*$")


def find_decl_block_end(src: str, decl_start: int) -> int:
    """Return the offset where the declaration starting at `decl_start`
    ends (i.e., the start of the next top-level declaration, or end of
    file)."""
    m = TOPLEVEL_RE.search(src, pos=decl_start + 1)
    return m.start() if m else len(src)


def split_decl_into_parts(
    decl_block: str, name_end: int
) -> tuple[str, str, str] | None:
    """Split a declaration block into `(binders, conclusion, body)`.

    `decl_block` starts at the keyword (`theorem`/`lemma`); `name_end`
    is the offset just past the declaration name. We scan from
    `name_end` for the *first* depth-zero `:` (introduces the
    conclusion type) and the *first* depth-zero `:=` (introduces the
    proof body). Returns `None` if either separator is absent.

    Edge case: a binder like `(h : ∀ x : T, P x)` contains an inner
    `:` at depth 1 (inside the paren). Our depth-tracking handles this
    correctly — we only flag the depth-zero `:`."""
    depth_paren = 0
    depth_brack = 0
    depth_brace = 0
    in_string = False
    binder_end = -1
    body_start = -1
    i = name_end
    n = len(decl_block)
    while i < n:
        c = decl_block[i]
        nxt = decl_block[i + 1] if i + 1 < n else ""
        if in_string:
            if c == '"' and (i == 0 or decl_block[i - 1] != "\\"):
                in_string = False
            i += 1
            continue
        if c == '"':
            in_string = True
            i += 1
            continue
        if c == "(":
            depth_paren += 1
        elif c == ")":
            depth_paren -= 1
        elif c == "[":
            depth_brack += 1
        elif c == "]":
            depth_brack -= 1
        elif c == "{":
            depth_brace += 1
        elif c == "}":
            depth_brace -= 1
        elif (
            depth_paren == 0
            and depth_brack == 0
            and depth_brace == 0
        ):
            if c == ":" and nxt == "=":
                body_start = i + 2
                break
            if binder_end < 0 and c == ":" and nxt != "=":
                binder_end = i
        i += 1
    if body_start < 0:
        return None
    if binder_end < 0:
        # Theorem with no binders — the `:` immediately follows the name.
        # Find the first depth-zero `:` (which will be the same as
        # body_start - 2 minus 0 — but we know `body_start - 2` is `:=`,
        # so the first `:` was at body_start - 2 which we already
        # processed). In this case there are no binders to walk.
        binder_end = name_end
    return (
        decl_block[name_end:binder_end],
        decl_block[binder_end + 1: body_start - 2],
        decl_block[body_start:],
    )


def extract_explicit_binders(signature: str) -> list[tuple[str, int]]:
    """Extract names of explicit-binder hypotheses from a declaration's
    signature. An explicit binder is a top-level `(name1 name2 : Type)`
    paren group with a `:` separator. Implicit `{...}`, instance `[...]`,
    and strict-implicit `⦃...⦄` binders are not hypotheses for the
    purposes of this gate.

    Returns a list of `(name, after_binder_offset)` pairs, where
    `after_binder_offset` is the offset *just past* the closing paren of
    the binder that bound `name`. The check then verifies that `name`
    appears in `signature[after_binder_offset:] + body`, which captures
    use in either the conclusion type or the proof body."""
    names: list[tuple[str, int]] = []
    depth_paren = 0
    depth_brack = 0
    depth_brace = 0
    in_string = False
    paren_start = -1
    i = 0
    n = len(signature)
    while i < n:
        c = signature[i]
        if in_string:
            if c == '"' and (i == 0 or signature[i - 1] != "\\"):
                in_string = False
            i += 1
            continue
        if c == '"':
            in_string = True
            i += 1
            continue
        if c == "(":
            if depth_paren == 0 and depth_brack == 0 and depth_brace == 0:
                paren_start = i
            depth_paren += 1
        elif c == ")":
            depth_paren -= 1
            if (
                depth_paren == 0
                and depth_brack == 0
                and depth_brace == 0
                and paren_start >= 0
            ):
                binder = signature[paren_start + 1: i]
                # Find the top-level `:` separator inside this binder.
                inner_p = inner_b = inner_c = 0
                colon_pos = -1
                for j, cc in enumerate(binder):
                    if cc == "(":
                        inner_p += 1
                    elif cc == ")":
                        inner_p -= 1
                    elif cc == "[":
                        inner_b += 1
                    elif cc == "]":
                        inner_b -= 1
                    elif cc == "{":
                        inner_c += 1
                    elif cc == "}":
                        inner_c -= 1
                    elif (
                        inner_p == 0
                        and inner_b == 0
                        and inner_c == 0
                        and cc == ":"
                    ):
                        # Reject `:=` — that signals a let-style binding
                        # rather than a type ascription.
                        if j + 1 < len(binder) and binder[j + 1] == "=":
                            colon_pos = -1
                            break
                        colon_pos = j
                        break
                after_binder = i + 1
                if colon_pos > 0:
                    names_part = binder[:colon_pos].strip()
                    for tok in names_part.split():
                        if IDENT_RE.match(tok):
                            names.append((tok, after_binder))
                paren_start = -1
        elif c == "[":
            depth_brack += 1
        elif c == "]":
            depth_brack -= 1
        elif c == "{":
            depth_brace += 1
        elif c == "}":
            depth_brace -= 1
        i += 1
    return names


def body_uses_consuming_tactic(body: str) -> bool:
    """Return `True` iff the proof body contains any token that is in
    `HYPOTHESIS_CONSUMING_TACTICS`."""
    # Find every identifier-like token; check membership.
    for tok in re.finditer(r"\b[a-zA-Z_][a-zA-Z_0-9!?]*\b", body):
        if tok.group(0) in HYPOTHESIS_CONSUMING_TACTICS:
            return True
    return False


def hypothesis_appears_in_body(name: str, body: str) -> bool:
    """Return `True` iff `name` appears as a standalone token in `body`.

    Uses negative lookbehind/lookahead instead of `\\b` because Lean
    identifiers can contain `'` (e.g., `u'`, `v'`, `e'`), which
    Python's `\\b` treats as a word boundary and would split into
    `u` + `'`. The custom boundary treats `[A-Za-z_0-9']` as
    word-equivalent."""
    pattern = (
        r"(?<![A-Za-z_0-9\'])"
        + re.escape(name)
        + r"(?![A-Za-z_0-9\'])"
    )
    return bool(re.search(pattern, body))


def line_of_offset(raw_src: str, offset: int) -> int:
    """Convert a character offset into a 1-indexed line number in the
    original source (before comment-stripping)."""
    return raw_src.count("\n", 0, offset) + 1


def audit_file(path: Path) -> list[tuple[int, str, str]]:
    """Audit one `.lean` file. Returns a list of `(line, theorem_name,
    hypothesis_name)` violations."""
    raw = path.read_text(encoding="utf-8", errors="replace")
    src = strip_comments(raw)
    rel = path.relative_to(ROOT)
    findings: list[tuple[int, str, str]] = []
    for m in DECL_START_RE.finditer(src):
        thm_name = m.group(2)
        decl_start = m.start()
        name_end_global = m.end()
        decl_end = find_decl_block_end(src, decl_start)
        decl_block = src[decl_start:decl_end]
        name_end_local = name_end_global - decl_start
        split = split_decl_into_parts(decl_block, name_end_local)
        if split is None:
            continue
        binders_text, conclusion, body = split
        if body_uses_consuming_tactic(body):
            continue
        binders = extract_explicit_binders(binders_text)
        # `extract_explicit_binders` returns offsets into `binders_text`.
        # Convert each to an offset just past its closing paren in
        # `decl_block`, then check `decl_block[that_offset:]` for the
        # name. This covers consumption via subsequent binders' types,
        # the conclusion type, and the proof body uniformly.
        binders_text_offset_in_decl = name_end_local
        for name, after_binder_in_text in binders:
            if name.startswith("_"):
                continue
            allow_match = any(
                str(rel).endswith(suffix) and thm_name == allow_name
                for suffix, allow_name in ALLOW_LIST
            )
            if allow_match:
                continue
            after_in_decl = binders_text_offset_in_decl + after_binder_in_text
            search_text = decl_block[after_in_decl:]
            if not hypothesis_appears_in_body(name, search_text):
                line = line_of_offset(raw, decl_start)
                findings.append((line, thm_name, name))
    return findings


def main(argv: list[str]) -> int:
    args = list(argv)
    if len(args) >= 2 and args[0] == "--allow":
        allow_path = Path(args[1])
        if not allow_path.is_file():
            print(f"error: allow file not found at {allow_path}", file=sys.stderr)
            return 2
        ALLOW_LIST.update(read_allow_file(allow_path))
        args = args[2:]
    if not args:
        print("usage: audit_hypothesis_consumption.py [--allow FILE] DIR [DIR ...]",
              file=sys.stderr)
        return 2
    source_dirs = [ROOT / d for d in args]
    for source_dir in source_dirs:
        if not source_dir.is_dir():
            print(f"error: source directory not found at {source_dir}", file=sys.stderr)
            return 2
    files = sorted(f for d in source_dirs for f in d.rglob("*.lean"))
    total = 0
    for f in files:
        for line, thm, hyp in audit_file(f):
            rel = f.relative_to(ROOT)
            print(f"{rel}:{line}: theorem '{thm}': hypothesis '{hyp}' not consumed in proof body")
            total += 1
    if total:
        print(f"\nFAIL: {total} unconsumed hypothesis finding(s) across {len(files)} files.",
              file=sys.stderr)
        print("Consume the hypothesis in the proof, prefix it with '_' to mark it "
              "intentionally unused, or add it to the allow file with a justification.",
              file=sys.stderr)
        return 1
    print(f"OK: {len(files)} files audited; zero findings.")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
