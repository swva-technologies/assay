# AGENTS.md — schemeslug project guidance

> This file and `AGENTS.md` must remain byte-identical below this header. When
> updating one, update both in the same commit.

## What this project is

schemeslug is a Lean 4 model of the SCHEMENAME signature scheme on the Assay framework
(github.com/swva-technologies/assay) and VCVio: an executable model that reproduces the
reference's known-answer tests byte for byte, and proofs about the construction. The target
(reference repository, tag, commit, specification version) is in `docs/PLAN.md`.

The Lean library and namespace are `SCHEMENAME`. Never declare anything in a top-level
`Torsor` namespace (Mathlib has `class Torsor`); Assay's namespace is `Assay`.

For state, see `docs/PLAN.md` (milestones and the scheme contract), `docs/API_SURFACE.md`
(headline declarations and status) and `docs/DEVELOPMENT.md` (design and specification
quirks).

## Build and run

```bash
./scripts/setup_lean_env.sh
source ~/.elan/env
lake exe cache get              # Mathlib build cache (blocked in some cloud sessions)
lake build
lake build SCHEMENAME.Parameters   # one module
.lake/packages/assay/gates/axiom_audit.sh SCHEMENAME
lake env lean scripts/HeadlineStatements.lean
./scripts/fetch_kat.sh
lake exe kat
```

**Dependencies.** `lakefile.lean` requires Assay at a pinned commit; Mathlib and VCVio come
through it. To move them, bump Assay first, then this pin, keep `lean-toolchain` equal to
Assay's, and pin the workflow in `.github/workflows/lean4-build.yml` to the same commit.

Before committing any `.lean` file, build that module with `lake build <Module.Path>`.

## Conventions

- `autoImplicit := false`; import only the Mathlib modules needed, never `import Mathlib`.
- Every file under `SCHEMENAME/` starts with `module`, imports its API with `public import`,
  and opens `@[expose] public section`. `scripts/*.lean` are not modules.
- One commit per completed work unit; every commit builds.
- No `axiom`, no `sorry`. Cryptographic assumptions are `Prop`-valued hypotheses.
- Generic results go upstream: a lemma that does not mention SCHEMENAME belongs in Assay, a
  generic primitive (a block cipher, a hash, a generator) in VCVio's `VCVio/Algorithms/`.
- Names describe content, never provenance: no workstream, phase, audit, step, session or
  temporary markers in identifiers (Assay's `gates/check_naming.sh` in CI).
- Executable code on byte arrays; each executable function is proved equal to a
  mathematical specification or listed as tested only in `docs/API_SURFACE.md`.

## Absolute policies

- **Security-by-docstring prohibition.** An identifier named after a security property must
  prove it or carry it as an explicit hypothesis.
- **Release messaging.** Every external claim states the result's status from
  `docs/API_SURFACE.md`: Proved, Proved under assumption (name the assumption), Statement
  only (never cited), Tested.
- **Pull requests.** No agent-session URLs in PR bodies or review comments.
- **Findings about the reference.** A crash, an out-of-bounds access or a divergence from the
  specification is reported to the maintainer before anything else, and stays out of public
  repositories until its disclosure.

## Pre-merge checks

CI calls Assay's reusable workflow `assay-gates.yml` with roots `SCHEMENAME`: the build
without warnings, no `sorry`, no `axiom` declarations, manifest drift, hypothesis
consumption, the axiom audit, the headline statement freeze, the naming rule on new
declarations, and the known-answer tests (`lake exe kat`).
