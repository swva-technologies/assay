# Verification report

| Check | How | Expected |
|-------|-----|----------|
| Build | `lake build Assay` (CI; `Assay.Signatures` builds VCVio from source, warnings fail the build only where linters are configured) | success |
| No `sorry` | comment-aware grep in CI; `sorryAx` in the axiom audit | none |
| No custom axioms | `grep '^axiom'` in CI | none |
| Reductions isolation | CI step | `Assay/GroupAction/`, `Assay/Hardness/` import only Mathlib and each other |
| Axiom dependencies | `lake env lean scripts/AxiomAudit.lean` | every `Assay.*` constant depends only on `propext`, `Classical.choice`, `Quot.sound` |
| Headline statements | `lake env lean scripts/HeadlineStatements.lean` | compiles |
| Hypothesis consumption | `python3 scripts/audit_hypothesis_consumption.py` | zero violations |
| Manifest drift | CI step | `lakefile.lean` and `lake-manifest.json` agree |
| Naming rule | CI step on pull requests | no process-marker names in new declarations |

The headline results and their status are in `docs/API_SURFACE.md`. The
earlier 200 KB report described the removed cipher and is in git history at
`e7e289b`.

**Planned additions** (plan § 9.2): a dead-declaration report from the
headline roots, and an independent kernel re-check (`lean4checker`) at
release.
