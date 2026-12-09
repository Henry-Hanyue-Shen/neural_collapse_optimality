# Evidence: index

Records of the checks described in section 4 of the top-level README. Except for `BUILD_LOG.txt` and `FROZEN_STATEMENTS_CHECK.txt`,
which were produced for this release, they are copies of working files, edited only to remove local paths, machine names and the names
of working sessions, and (in `ADVERSARIAL_REVIEW.md`) items about material that is not part of this release; verdicts, findings and
mathematics are otherwise unchanged.

Conventions in these files. `audit/…` refers to the files that are in this folder (`evidence/…`). `audit/FINAL_CHECK_2026-12-09.txt`
(the build log of the development, read by the adversarial reviewer), `audit/skeleton/` (the frozen reference), `notes/` (working
notes), `sources/` (the arXiv TeX of the three papers) and `sources_versions/` (other versions and later papers) are not distributed;
the papers are cited in `docs/SOURCES.md`, and the build is recorded afresh in `BUILD_LOG.txt`. Line numbers that point into
`README.md` refer to the README of the development at the time of the review, not to the published one.

| File | Produced by | Covers | Conclusion |
|---|---|---|---|
| `BUILD_LOG.txt` | build log (standalone `lake exe cache get` and `lake build` of exactly the released files) | the six modules | Exit code 0, "Build completed successfully (8482 jobs)", 0 errors, 0 warnings, 0 `sorry`; nine axiom reports, all `[propext, Classical.choice, Quot.sound]`. |
| `FROZEN_STATEMENTS_CHECK.txt` | build tooling (comparison of the proved files with the pre-proof skeleton) | the six modules | `RESULT: 84 frozen declarations, 0 problems`. |
| `sig_diff_after_polish.txt` | build tooling (diff of elaborated signatures) | proved files against the audited skeleton | Six hunks, all removals of unused hypotheses or instance arguments; each new statement implies the old one. |
| `skeleton_as_audited/` | the formalizer (proof-free statement files) | the six statement files exactly as the auditor read them | (input to the audit) |
| `AUDIT_REPORT.md` | independent AI reviewer (saw only the proof-free skeleton and the papers); closing record by the formalizer | faithfulness of the headline statements to Fang et al., Lu–Steinerberger, Zhu et al. | All headline statements faithful (with stated differences); no vacuous hypothesis or degenerate definition; documentation findings applied. |
| `ADVERSARIAL_REVIEW.md` | Google Antigravity (Gemini 4 Hydrogen), adversarial review | definitions, small and boundary cases, Lean soundness, hand re-derivation of the proof steps, the two source corrections, README claims | No problem in the mathematics or the Lean development; README wording problems, since fixed. |
| `mathos/MATHOS_BRIEF.md` | the formalizer (brief sent to Open Math OS) | the two corrections of README section 2.1 and the cited 2025 monotonicity claim | (brief, no verdict) |
| `mathos/REPORT.md` | Open Math OS (hand derivation) | the claims of the brief | Both corrections confirmed; the cited 2025 monotonicity claim refuted (the step that uses it survives). |
| `litcheck/fang_versions.md` | AI literature-check agent | Fang et al.: arXiv v1–v3 and the published PNAS SI, later literature | The `K - 1` slip is present in all versions and the published SI; no erratum or later mention found. |
| `litcheck/zhu_versions.md` | AI literature-check agent | Zhu et al.: arXiv v1, NeurIPS 2021 main paper and supplement | No version states the `K² n λ_W λ_H < 1` condition; NeurIPS version already has `d ≥ K - 1`. |
| `litcheck/later_literature.md` | AI literature-check agent | later papers on the threshold and the Jensen constants | Threshold published by Hong and Ling (and derivable elsewhere); nobody links it to Zhu et al. Theorem 3.1. |
| `litcheck/recent_2025_2026.md` | AI literature-check agent | 2025–2026 papers citing Fang et al. or Zhu et al. (17 read) | Neither correction mentioned; threshold restated by Guo et al.; Theorem 3.1 still applied without the condition. |
