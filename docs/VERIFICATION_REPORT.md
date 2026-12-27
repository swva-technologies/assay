# Verification report

| Check | How | Expected |
|-------|-----|----------|
| Build | `lake build Assay` (CI; `Assay.Signatures` builds VCVio from source) | success, no warnings |
| No `sorry` | `gates/check_no_sorry.sh Assay`; `sorryAx` in the axiom audit | none |
| No custom axioms | `gates/check_no_axiom_decls.sh Assay` | none |
| Import layering | `scripts/check_layering.sh` | `Assay/GroupAction/`, `Assay/Hardness/` import only Mathlib and each other; `Assay/Kat/` only Lean's core, `Lean.Data.Json`, `VCVio.Algorithms.*` and itself; `Assay/Vole/` only Mathlib and itself; `Assay/BinaryField/` only Mathlib and itself, and its executable `Basic.lean` only Lean's core; `Assay/Lattice/` only Mathlib and itself; `Assay/Multivariate/` only Mathlib and itself; `Assay/SecurityLevel.lean` only Mathlib |
| Axiom dependencies | `gates/axiom_audit.sh Assay` | every `Assay.*` constant depends only on `propext`, `Classical.choice`, `Quot.sound` |
| Headline statements | `lake env lean scripts/HeadlineStatements.lean` | compiles |
| Hypothesis consumption | `python3 gates/audit_hypothesis_consumption.py Assay` | zero violations |
| Manifest drift | `python3 gates/check_manifest_drift.py` | `lakefile.lean` and `lake-manifest.json` agree |
| Harness self-test | `lake exe kat_selftest` | the NIST harness draws, `.rsp` round trip, toy scheme passes and every injected fault is reported; a toy ACVP vector set passes and every injected fault is reported; the differential runner agrees on a toy scheme with its C version through `differential/nist_sign_driver.c` under AddressSanitizer and UBSan, and reports every injected fault; the line runner's stream agrees with `differential/stream.h`, and an example line driver under the sanitizers agrees with its model while a wrong line and an out-of-bounds read are reported |
| Template | `scripts/test_template.sh` | a repository created from `template/` builds without warnings and passes its tests and the gates; a commit-pinned one has matching lakefile, manifest and workflow pins |
| Naming rule | `gates/check_naming.sh <base>` on pull requests | no process-marker names in new declarations |

All of these run in `.github/workflows/assay-gates.yml` (the gates scheme
repositories reuse) or after it in `.github/workflows/lean4-build.yml`.

The headline results and their status are in `docs/API_SURFACE.md`. The
earlier 200 KB report described the removed cipher and is in git history at
`e7e289b`.

**Planned additions** (plan § 9.2): a dead-declaration report from the
headline roots, and an independent kernel re-check (`lean4checker`) at
release.
