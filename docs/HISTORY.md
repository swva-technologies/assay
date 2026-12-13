# History

| Date | Event |
|------|-------|
| 2026-04 to 2026-11 | Orbcrypt developed as a symmetric encryption scheme (HGOE) with a Lean 4 formalisation of its correctness and of a probabilistic security chain, a GAP prototype, KEM/AEAD layers and partial Petrank–Roth and Grochow–Qiao reductions. |
| 2026-12-11 | Audit of commit `e7e289b`: HGOE is broken, the security chain is vacuous, two design-document claims are false. See `docs/CIPHER_RETROSPECTIVE.md`. |
| 2026-12-11 | New direction adopted: mechanised isomorphism reductions and verified group-action signatures. Plan: `docs/planning/PLAN_2026-12_REDUCTIONS_AND_GA_SIGNATURES.md`. |
| 2026-12-11 | Cipher code, GAP prototype, cipher documentation and per-workstream changelogs removed. Everything removed remains available in git history at `e7e289b`. |
| 2026-12-11 | Project renamed Torsor (D1). The Lean library, module root and namespace are `TorsorLib`, since Mathlib already has a `Torsor` class. Downstream repositories will be named `torsor-*`. |
| 2026-12-11 | Signatures paper draft added under `paper/signatures/` (milestone 2G). |
| 2026-12-11 | The LESS instance (monomial code equivalence, RREF canonical form, verified Gauss–Jordan elimination, LESS signatures) moved to its own repository, github.com/swva-technologies/torsor-less, which requires this one at a pinned commit (milestone 2H). |
| 2026-12-12 | The generic Σ-protocol combinators (products, parallel repetition, special HVZK) moved from `TorsorSig` into VCVio on the `swva-technologies/VCVio` fork, whose main also carries the generated-key HVZK patch; `TorsorSig` now uses VCVio's names. |
| 2026-12-12 | Reference-specification work begun (milestone 2I). The generic GGM seed tree — the compression of the revealed round seeds, with rebuild correctness — added to the core as `TorsorSig/SeedTree.lean`; the LESS-specific layout, SHAKE expansion and byte encodings will follow in `torsor-less`. NIST did not advance LESS or MEDS to round 3 (May 2026), so the target is the frozen round-2 submission and its maintained reference code. |
| 2026-12-12 | VCVio pin moved to fork main `c9d2d3a`, which adds Rijndael block encryption (AES-128/192/256, Rijndael-256-256) and the NIST known-answer-test generator under `VCVio/Algorithms/`, for the downstream LESS and SDitH reference models. No change to this repository's results. |
| 2026-12-13 | Project renamed **Assay** and widened into a framework for machine-checking cryptographic reference specifications of several families (executable reference, byte-exact known-answer tests, theorems on the same definitions). Repository `swva-technologies/assay`; `TorsorLib` and `TorsorSig` merged into one library whose module root and namespace are `Assay` (`Assay.Reductions` builds without VCVio, `Assay.Signatures` with it). Scheme repositories renamed `assay-less` and `assay-sdith`. The known-answer-test harness, shared CI gates and a VOLE-in-the-head layer are to follow. |
