# Signatures paper (draft)

Milestone 2G of `docs/planning/PLAN_2026-12_REDUCTIONS_AND_GA_SIGNATURES.md`:
a paper on the machine-checked group-action signatures (`Assay.Signatures`) and the
LESS instance (`LESS`, now in
[assay-less](https://github.com/swva-technologies/assay-less)).

- `main.tex`: the draft, in the ACM `acmart` class (`sigplan`), the format
  of CPP. Switch the class if another venue is chosen; the plan lists CSF, a
  CCS workshop and CPP.
- `refs.bib`: the bibliography, checked against the published versions
  (December 2026).

Build with `latexmk -pdf main.tex` (needs TeX Live with `acmart`).

Every Lean claim in the draft must keep the status given in
`docs/API_SURFACE.md` (release messaging policy in `CLAUDE.md`): the bounds
are proved; security of a concrete instance is proved only under the
assumption that its key-recovery problem is hard on average.
