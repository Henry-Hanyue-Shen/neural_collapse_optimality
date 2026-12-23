# Neural collapse: global optimality, formalized in Lean 4 + Mathlib

Six Lean files (2,248 lines) in `NeuralCollapse/`, with no `sorry`. Lean 4.30.0, Mathlib v4.30.0.
Author: Henry H. Shen. Licence: MIT + NO CLAUDE License (MITNC-1.0) (see `LICENSE`).

Paper: H. H. Shen, "Neural Collapse Optimality under Cross-Entropy Loss, Formalized in Lean 4" (preprint, 2026), in
`paper/Shen_Neural_Collapse_Lean.pdf`.

Under the unconstrained features model (the last-layer features are free optimisation variables) every global minimizer of the
cross-entropy loss shows neural collapse: NC1 (features of a class equal the class mean), NC2 (class means form a simplex equiangular
tight frame), NC3 (classifier rows are aligned with the class means). This library formalizes three published theorems of this kind,
proved from one lemma chain, together with a library on simplex equiangular tight frames. While formalizing them, errors in two of the
published proofs and statements were found and corrected (section 2.1).

## Build

```
lake exe cache get    # download the prebuilt Mathlib cache
lake build            # build the library NeuralCollapse (six modules)
```

The toolchain is pinned in `lean-toolchain`, and the Mathlib revision in `lakefile.toml` and `lake-manifest.json`. A standalone run of
these two commands on exactly the released files is recorded in `evidence/BUILD_LOG.txt` (section 4).

## 1. The theorems, in ordinary mathematics and in Lean

Notation: `K ≥ 2` classes, `n ≥ 1` examples per class, features `h_{k,i} ∈ ℝ^p`, classifier rows `w_k ∈ ℝ^p`, bias `b ∈ ℝ^K`.
A family `m_1, …, m_K` is a **simplex ETF** when `‖m_k‖ = 1` and `⟨m_k, m_l⟩ = -1/(K-1)` for `k ≠ l`
(`NeuralCollapse.IsSimplexETF`; equivalently the Gram matrix is `K/(K-1) (I - 11ᵀ/K)`, `isSimplexETF_iff_gram`).
All statements in sections 1.1–1.3 are in `NeuralCollapse/Main.lean` with the objectives written out. The general versions (any finite
index types, any real inner product space) are in the other files. Section 1.4 describes `NeuralCollapse/SimplexETF.lean`.

### 1.1 Layer-peeled model (norm constraints). Fang, He, Long, Su, PNAS 2021, arXiv:2101.12699, Theorem 1

Problem: minimise `(1/(Kn)) Σ_k Σ_i -log( exp⟨w_k,h_{k,i}⟩ / Σ_j exp⟨w_j,h_{k,i}⟩ )` subject to
`(1/K) Σ_k ‖w_k‖² ≤ E_W` and `(1/K) Σ_k (1/n) Σ_i ‖h_{k,i}‖² ≤ E_H`.

Theorem. Let `p ≥ K - 1` and `E_W, E_H > 0`. `(W, H)` is a global minimizer if and only if there is a simplex ETF `m` with
`h_{k,i} = √E_H · m_k` and `h_{k,i} = √(E_H/E_W) · w_k` for all `k, i`. The minimum is `log(1 + (K-1) exp(-(K/(K-1)) √(E_W E_H)))`.

```lean
theorem fang_he_long_su_theorem_1 {K n p : ℕ} (hK : 2 ≤ K) (hn : 1 ≤ n) (hp : K ≤ p + 1)
    {EW EH : ℝ} (hEW : 0 < EW) (hEH : 0 < EH) (W : Fin K → EuclideanSpace ℝ (Fin p))
    (H : Fin K → Fin n → EuclideanSpace ℝ (Fin p)) :
    lpIsMinimizer EW EH W H ↔
      ∃ M : Fin K → EuclideanSpace ℝ (Fin p), IsSimplexETF M ∧
        (∀ k i, H k i = Real.sqrt EH • M k) ∧ ∀ k i, H k i = Real.sqrt (EH / EW) • W k

theorem fang_he_long_su_exists ... :   -- a global minimizer exists, with the explicit minimal value
    ∃ W H, lpIsMinimizer EW EH W H ∧
      lpObjective W H = Real.log (1 + ((K : ℝ) - 1) * Real.exp (-((K : ℝ) / ((K : ℝ) - 1) * Real.sqrt (EW * EH))))
```

NC1–NC3 at every global minimizer, with `μ_k = (1/n) Σ_i h_{k,i}` (`neural_collapse_nc1_nc2_nc3`):
- NC1: `h_{k,i} = μ_k`;
- NC2: `‖μ_k‖ = √E_H`, `⟨μ_k, μ_l⟩ = -E_H/(K-1)` for `k ≠ l`, `Σ_k μ_k = 0`, and `μ_k/√E_H` is a simplex ETF;
- NC3: `w_k = √(E_W/E_H) · μ_k`.

The paper's theorem states "every global minimizer has this form"; the converse and the minimal value come from its proof. Both directions
are proved here. `K ≥ 2` and `n ≥ 1` are implicit in the paper. `E_W, E_H > 0` is stated by the paper where the model is introduced
("two positive scalars"). `p ≥ K - 1` is the standing assumption of its balanced section.

### 1.2 Unit-sphere version, as a corollary. Lu, Steinerberger, arXiv:2012.08465, Theorem 1

Theorem. Let `n ≥ 2`, `d ≥ n - 1`. Among all unit vectors `u_i, v_i ∈ ℝ^d` (`i = 1..n`), the pair `(u, v)` minimises
`L(u,v) = Σ_i log( Σ_j exp⟨v_j,u_i⟩ / exp⟨v_i,u_i⟩ )` if and only if `u` is a simplex ETF and `v = u`.
The minimum is `n log(1 + (n-1) exp(-n/(n-1)))` and is attained.
The hypothesis `n ≥ 2` is implicit in the paper and is needed, since for `n = 1` the objective is identically `0`. The paper says that
the global minimum "corresponds to the case where" `u` is a simplex ETF and `u = v`, and this is read as `↔`, as in its proof (docstring
of `lu_steinerberger_theorem_1`).

```lean
theorem lu_steinerberger_theorem_1 {n d : ℕ} (hn : 2 ≤ n) (hd : n ≤ d + 1)
    (u v : Fin n → EuclideanSpace ℝ (Fin d)) (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1) :
    (∀ u' v' : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, ‖u' i‖ = 1) → (∀ i, ‖v' i‖ = 1) →
        ∑ i, Real.log ((∑ j, Real.exp ⟪v j, u i⟫_ℝ) / Real.exp ⟪v i, u i⟫_ℝ) ≤
          ∑ i, Real.log ((∑ j, Real.exp ⟪v' j, u' i⟫_ℝ) / Real.exp ⟪v' i, u' i⟫_ℝ)) ↔
      IsSimplexETF u ∧ v = u
theorem lu_steinerberger_exists ...   -- a minimizer exists; minimal value as above
```

### 1.3 Weight decay, with bias. Zhu, Ding, Zhou, Li, You, Sulam, Qu, NeurIPS 2021, arXiv:2105.02375, Theorem 3.1

Objective: `f(W,H,b) = (1/(Kn)) Σ_k Σ_i CE(W h_{k,i} + b, k) + (λ_W/2) Σ_k ‖w_k‖² + (λ_H/2) Σ_{k,i} ‖h_{k,i}‖² + (λ_b/2) Σ_k b_k²`.

Theorem. Let `d ≥ K - 1`, `λ_W, λ_H > 0`, `λ_b ≥ 0`. Every global minimizer `(W, H, b)` satisfies, with `ρ = Σ_k ‖w_k‖²`:
`‖w_k‖² = ρ/K` and `⟨w_k, w_l⟩ = -ρ/(K(K-1))` for `k ≠ l` (that is `W Wᵀ = (ρ/(K-1)) (I - 11ᵀ/K)`);
`h_{k,i} = √(λ_W/(λ_H n)) · w_k` and `Σ_k h_{k,i} = 0`; `b` is constant, and `b = 0` or `λ_b = 0`.

```lean
theorem zhu_et_al_theorem_3_1 {K n d : ℕ} (hK : 2 ≤ K) (hn : 1 ≤ n) (hd : K ≤ d + 1)
    {lW lH lb : ℝ} (hlW : 0 < lW) (hlH : 0 < lH) (hlb : 0 ≤ lb)
    (W : Fin K → EuclideanSpace ℝ (Fin d)) (H : Fin K → Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin K → ℝ)
    (hmin : ∀ W' H' b', ufmObjective lW lH lb W H b ≤ ufmObjective lW lH lb W' H' b') :
    (∀ k, ‖W k‖ ^ 2 = (∑ l, ‖W l‖ ^ 2) / (K : ℝ)) ∧
      (∀ k l, k ≠ l → ⟪W k, W l⟫_ℝ = -(∑ m, ‖W m‖ ^ 2) / ((K : ℝ) * ((K : ℝ) - 1))) ∧
      (∀ k i, H k i = Real.sqrt (lW / (lH * (n : ℝ))) • W k) ∧
      (∀ i, ∑ k, H k i = 0) ∧
      ∃ b₀ : ℝ, (∀ k, b k = b₀) ∧ (b₀ = 0 ∨ lb = 0)
theorem zhu_et_al_exists ...       -- f has a global minimizer
theorem zhu_et_al_nontrivial ...   -- W ≠ 0 at a global minimizer ⇔ K² n λ_W λ_H < 1; then w_k/‖w_k‖ is a simplex ETF
```

Differences from the paper, all stated in the docstring: the scale-free Gram identity replaces the paper's normalisation by the row norm
(which is undefined when `W = 0`); `λ_b ≥ 0` instead of `λ_b > 0`; the dimension hypothesis `d ≥ K - 1` is that of the NeurIPS
proceedings version (arXiv v1 has `d ≥ K`). The existence theorem and the threshold `K² n λ_W λ_H < 1` are not in Zhu et al.; the
threshold is in Hong and Ling (arXiv:2309.09725, Theorem 3.1(c)), see section 2. The proof does not use the gradient of `f` or its
critical-point equations: a global minimizer of `f` attains the layer-peeled bound for its own energies, and the balance
`λ_W ‖W‖² = λ_H ‖H‖²` comes from global minimality along the rescaling `(tW, H/t)`.

### 1.4 Simplex ETF library (`NeuralCollapse/SimplexETF.lean`)

`IsSimplexETF`; Gram characterisation (`isSimplexETF_iff_gram`); the matrix definition of the literature
`√(K/(K-1)) P (I - 11ᵀ/K)`, `PᵀP = I`, gives a simplex ETF (`isSimplexETF_of_orthonormal`) and, when `dim ≥ K`, every simplex ETF
arises this way (`IsSimplexETF.exists_orthonormal`); existence iff `K ≤ dim + 1` (`exists_isSimplexETF_iff`,
`exists_isSimplexETF_fin_iff`); sum zero, injectivity, invariance under linear isometries, tight-frame identity on the span.

## 2. Sources

- J. Lu and S. Steinerberger, "Neural collapse under cross-entropy loss", Applied and Computational Harmonic Analysis 59,
  224–241, 2022. doi:10.1016/j.acha.2021.12.011. arXiv:2012.08465 ("Neural collapse with cross-entropy loss"; the TeX of the arXiv
  version was used).
- C. Fang, H. He, Q. Long and W. J. Su, "Exploring deep neural networks via layer-peeled model: Minority collapse in imbalanced
  training", Proceedings of the National Academy of Sciences 118(43), e2103091118, 2021. doi:10.1073/pnas.2103091118. arXiv:2101.12699
  (v1–v3; the TeX of v3 was used).
- Z. Zhu, T. Ding, J. Zhou, X. Li, C. You, J. Sulam and Q. Qu, "A geometric analysis of neural collapse with unconstrained features",
  Advances in Neural Information Processing Systems 34 (NeurIPS 2021). arXiv:2105.02375 (v1).
- W. Hong and S. Ling, "Neural collapse for unconstrained feature model under cross-entropy loss with imbalanced data",
  Journal of Machine Learning Research 25(192), 1–48, 2024. arXiv:2309.09725 (v2). The threshold cited in section 2.1 is
  Theorem 3.1(c) of arXiv v2 and Theorem 2(c)(i) of the JMLR version.

Statements and theorem numbers were read from the arXiv TeX sources; details and the reason for each choice are in `docs/SOURCES.md`, and
the hand proof, lemma by lemma, is in `docs/BLUEPRINT.md`. The layer-peeled theorem follows Fang et al. because its theorem contains
NC1–NC3 (several examples per class) and its proof is a chain of elementary inequalities with explicit equality cases. Lu–Steinerberger's
theorem (one example per class, so no NC1) is a corollary.

### 2.1 Corrections to the sources, and whether the literature already has them

Found while formalizing; none affects the truth of the three theorems as formalized. Each was then checked against the other versions of
the paper and against later literature on 2026-12-09 (notes with locations: `evidence/litcheck/`). "Not found" below means not found in
what was read, which is listed in those notes.

1. **Fang et al., SI proof of Theorem 1: a constant is off by the factor `K - 1`.** With `C_a = exp(√(E_H E_W))`,
   `C_b = exp(-√(E_H E_W)/(K-1))` the equality condition of the Jensen step reads `⟨h,w_k⟩ - ⟨h,w_k'⟩ = log(C_a (K-1)/C_b)`, which exceeds
   the logit gap `T = (K/(K-1))√(E_W E_H)` of the collapsed configuration by `log(K-1)`. The printed bound is
   `L_0 = log(1+e^{-T}) + (e^{-T}/(1+e^{-T})) log(K-1)`, a valid lower bound that is strictly below the true minimum
   `log(1+(K-1)e^{-T})` for `K ≥ 3` (equal for `K = 2`), so the sentence that `L_0` is the global minimum fails as printed. Taking
   `C_b = (K-1) exp(-√(E_H E_W)/(K-1))` repairs the proof; the Lean proof uses these weights (`ceFloor_sub_le_ce`).
   arXiv v1 and v2 had further slips in the same passage, a missing minus sign in `L_0` and an equality condition with wrong indices and
   `log(C_b/C_a)`. These were fixed in v3, while the constants were not (`evidence/litcheck/fang_versions.md`).
   Status in the literature: present in all three arXiv versions (v1, v2, v3) and in the published PNAS SI Appendix (read 2026-12-09:
   the constants on p. 2, the equality condition with `log(C_a(K-1)/C_b)` on p. 3 line 25, and "`L_0` is the global minimum" on p. 3
   lines 31–32). In the same SI the proof of the contrastive theorem (Theorem 3, p. 6) does set `C_b := (K-1) exp(-√(E_H E_W))`, with the
   factor. No erratum (PubMed, Crossref) and no later paper mentioning the slip was found. Zhu et al. re-derive the bound with the correct
   weights without commenting on the difference. A second pass restricted to 2025–2026 (17 papers read;
   `evidence/litcheck/recent_2025_2026.md`) found no mention either: Du, He and Su (arXiv:2605.12756v1, 2026; He and Su are authors of
   the 2021 paper) apply Jensen with weights equal to the softmax probabilities, the correct form, without referring to the 2021 constants.
2. **Zhu et al., Theorem 3.1: the simplex-ETF clause needs `K² n λ_W λ_H < 1`.** The theorem normalises by the common row norm of `W`
   for all `λ_W, λ_H > 0`; for `K² n λ_W λ_H ≥ 1` every global minimizer has `W = 0` and `H = 0` (`zhu_et_al_nontrivial`), where that
   clause has no meaning. Status in the literature: the condition is absent from arXiv v1 and from the NeurIPS 2021 proceedings version.
   The threshold itself is already published: Hong and Ling, arXiv:2309.09725v2, Theorem 3.1(c) (balanced case: zero solution iff
   `N λ_Z ≥ √(N/K)`, `λ_Z = √(λ_W λ_H)`, `N = Kn`, which is `K² n λ_W λ_H ≥ 1`; read from the TeX, they assume `d ≥ K`, `λ_b > 0`),
   and, according to the literature-check notes, it also follows from Lemma D.3 of Thrampoulidis et al. (arXiv:2208.05512) after a change
   of normalisation; the MSE analogue is in Zhou et al. (arXiv:2203.01238) and Tirer and Bruna (arXiv:2202.08087). Hong and Ling say their
   balanced case recovers Zhu et al. and do not remark that Zhu's statement lacks the zero case; no paper read states that Theorem 3.1
   needs the condition, and several later papers restate it for all `λ`. So the threshold is not new; what is added here is the
   machine-checked statement under `d ≥ K - 1` and `λ_b ≥ 0`, and the explicit link to Theorem 3.1.
   The same holds for 2025–2026 (second pass, 17 papers read). The threshold is printed again by Guo, Andriopoulos, Zhao, Ling, Dong and
   Ross, "Cross Entropy versus Label Smoothing: A Neural Collapse Perspective" (arXiv:2402.03979v3, read from the TeX): zero solution iff
   `√(KN) λ_Z + δ ≥ 1` with smoothing parameter `δ`, which for `δ = 0` is `K² n λ_W λ_H ≥ 1`; they do not relate it to Zhu's statement.
   Papers of 2025–2026 still apply Theorem 3.1 with no condition on `λ`; for example the appendix proof of the UFM lemma in Súkeník,
   Lampert and Mondelli (arXiv:2505.15239, read from the TeX) invokes it and says that the size of the optimal vectors increases with the
   regularisation strength, which is the opposite of what the threshold gives (whether their lemma is affected was not examined).
3. **Zhu et al., dimension condition.** arXiv v1 assumes `d ≥ K` and remarks that this is necessary. The NeurIPS proceedings version
   already has `d ≥ K - 1` (and "necessary … if `K > d + 1`"), so this is corrected by the authors; `exists_isSimplexETF_fin_iff` is the
   formal counterpart.
4. Small slips that remain in all versions read: Zhu et al.'s appendix restatement writes the Gram identity with `W*ᵀW*` (dimensions only
   match for `W* W*ᵀ`) and assumes `λ_b > 0` although the conclusion says "`b = 0` or `λ_b = 0`"; the footnote to Definition 1 of Fang et
   al. (case `p = K - 1`) cannot be read literally; Lu–Steinerberger's Theorem 1 needs `n ≥ 2`.
5. **Other formalizations.** No formalization of neural collapse, the unconstrained features model or simplex-ETF optimality in Lean,
   Coq/Rocq, Isabelle or HOL was found (web and arXiv searches on 2026-12-09; absence from search results only).

Independent check by Open Math OS (2026-12-09; brief `evidence/mathos/MATHOS_BRIEF.md`, result `evidence/mathos/REPORT.md`). It
re-derived items 1 and 2 by hand and confirmed every claim of the brief: the printed constant in Fang et al. gives the equality gap
`T + log(K-1)`, the printed `L_0` is strictly slack for `K ≥ 3` and exact for `K = 2`, no reading of the printed proof rescues the
attainment step, and the repaired constant works; for Zhu et al. the minimizer is zero exactly when `K² n λ_W λ_H ≥ 1` (including
equality), and the logit gap matches Hong and Ling's formula. For the sentence quoted from arXiv:2505.15239 it found that the norm of the
optimal features is strictly decreasing in `λ_H` (it tends to infinity as `λ_H → 0` and to `0` at the threshold), so the stated
monotonicity is the wrong way round, while the step that uses it (a `λ_H` giving a prescribed norm exists) survives. These are hand
derivations by another system, not machine proofs; the Lean theorems do not depend on them.

Coverage of the 2025–2026 pass: OpenAlex lists 219 works from 2025–2026 citing Fang et al. or Zhu et al.; about 30 look like theory of
the model by title; 17 were read (3 of them from the TeX, the rest through arXiv HTML extracts). The unread ones are listed in the notes.

## 3. File map

| File | Lines | Content |
|---|---|---|
| `NeuralCollapse.lean` | 6 | imports the six modules |
| `NeuralCollapse/SimplexETF.lean` | 337 | simplex ETF definition and library |
| `NeuralCollapse/CrossEntropy.lean` | 250 | `ce`, `margin`, tangent lower bound `ceFloor_sub_le_ce` and its equality case (Lemma A) |
| `NeuralCollapse/LayerPeeled.lean` | 698 | lower bound, equality case, attainment, Fang et al. Theorem 1, NC1–NC3 (general form, with optional bias) |
| `NeuralCollapse/LuSteinerberger.lean` | 127 | Lu–Steinerberger Theorem 1 as a corollary |
| `NeuralCollapse/Regularized.lean` | 508 | Zhu et al. Theorem 3.1, existence of a minimizer, threshold |
| `NeuralCollapse/Main.lean` | 328 | headline theorems for `Fin K`, `Fin n`, `ℝ^p`, objectives written out; `#print axioms` |
| `docs/BLUEPRINT.md` | | the hand proof, lemma by lemma (A–G, R1–R7) |
| `docs/SOURCES.md` | | what each paper states, theorem numbers, why these versions |
| `evidence/` | | build log, frozen-statement check, audit report, independent reviews, literature-check notes; index in `evidence/README.md` |

## 4. Checks performed

- **Machine check** (`evidence/BUILD_LOG.txt`). Standalone `lake exe cache get` and `lake build` of exactly the released files with
  Lean 4.30.0 and Mathlib v4.30.0: exit code 0, "Build completed successfully (8482 jobs)", 0 errors, 0 warnings, 0 `sorry`. The nine
  `#print axioms` reports at the end of `Main.lean` (`fang_he_long_su_theorem_1`, `fang_he_long_su_exists`,
  `neural_collapse_nc1_nc2_nc3`, `lu_steinerberger_theorem_1`, `zhu_et_al_theorem_3_1`, `zhu_et_al_exists`, `zhu_et_al_nontrivial`,
  `lu_steinerberger_exists`, `exists_isSimplexETF_fin_iff`) all list exactly `[propext, Classical.choice, Quot.sound]`.
- **Statements frozen before the proofs.** The statements were written first, as a proof-free skeleton that compiles with `sorry`, and
  frozen. After the proofs, every frozen declaration was compared with the skeleton: `RESULT: 84 frozen declarations, 0 problems`
  (`evidence/FROZEN_STATEMENTS_CHECK.txt`). The skeleton exactly as the auditor read it is in `evidence/skeleton_as_audited/`. The
  lint clean-up pass after the audit removed three unused hypotheses (`hEH` in `IsCollapsed.risk_eq`; `hlW`, `hlH` in
  `IsRegMinimizer.balance`) and unused instance arguments from five theorems; each new statement implies the old one and no headline
  statement changed (`evidence/sig_diff_after_polish.txt`, and the record at the end of `evidence/AUDIT_REPORT.md`).
- **Independent statement audit** (`evidence/AUDIT_REPORT.md`). A fresh reviewer that saw only the proof-free skeleton and the papers
  found all headline statements faithful, no vacuous hypothesis, no degenerate definition, and the theorem numbers correct. Its
  documentation findings were applied: the docstrings state every difference from the papers, and `lu_steinerberger_exists` and
  `exists_isSimplexETF_fin_iff` were added.
- **Hand re-derivation of the two corrections** by Open Math OS (`evidence/mathos/REPORT.md`, brief in `evidence/mathos/MATHOS_BRIEF.md`):
  both corrections of section 2.1 confirmed.
- **Adversarial review** by Google Antigravity (Gemini 4 Hydrogen) (`evidence/ADVERSARIAL_REVIEW.md`). It found no problem in the mathematics or in
  the Lean development, and wording issues in the README, which were applied (among them the positivity of `E_W, E_H` in Fang et al.,
  the scope of `Main.lean`, and the slips of arXiv v1 and v2).
- **Literature check** (`evidence/litcheck/`): other versions of the papers and later literature, as summarised in section 2.1.

## 5. How the proof goes (one chain for all three theorems)

1. Lemma A (tangent bound): `CE(z, k) ≥ log(1+(K-1)e^{-t}) - β(t)(margin - t)` for every `t`, equality iff the label logit exceeds every
   other logit by exactly `t` (weighted Jensen for `log`).
2. Lemma B: summed over the classes, the margins are `(K/(K-1)) Σ_k ⟨w_k, h_{k,i} - h̄_i⟩`; the bias cancels.
3. Lemma C: Young's inequality as an exact identity, so its equality case is free.
4. D: every feasible point has risk at least `log(1+(K-1)exp(-(K/(K-1))√(E_W E_H)))`. E: equality forces `h_{k,i} = √(E_H/E_W) w_k`,
   equal norms, pairwise inner products `-E_W/(K-1)`, constant bias. F: collapsed configurations attain the bound. G: a simplex ETF exists
   iff `K ≤ dim + 1`.
5. Fang et al. Theorem 1 = D + E + F + G. Lu–Steinerberger Theorem 1 = the case `n = 1`, `E_W = E_H = 1`. Zhu et al. Theorem 3.1 =
   D + E + F applied at the minimizer's own energies, plus a rescaling argument and a compactness argument.

## 6. How this was produced

This formalization was produced by Henry H. Shen with an orchestrated workflow of AI systems.

- Claude Fable 5.2 (Anthropic, in Claude Code) read the source papers, wrote the Lean definitions, the theorem statements and the proof
  blueprint, coordinated the other systems and ran the verification.
- OpenAI Codex (model `gpt-6-astra`) wrote the Lean proofs.
- Separate Claude Opus 5.5 instances, which saw only the proof-free statements and the papers, audited the statements and carried out
  the literature search.
- Google Antigravity (Gemini 4 Hydrogen) performed an independent adversarial review.
- Open Math OS (Kimi K3.1 Pro) re-derived the two corrections of section 2.1 by hand.

Every proof is checked by the Lean 4 kernel (Lean 4.30.0, Mathlib v4.30.0). The statements of the main theorems were fixed before any
proof was written and compared mechanically with the final files. The author chose the problem, directed the work, decided what is
claimed, and is responsible for the content.

## 7. Acknowledgement

The author thanks the Stevens Institute for Artificial Intelligence (SIAI) for providing the computing hardware on which this
formalization was developed and checked.

## 8. Licence

MIT + NO CLAUDE License (MITNC-1.0), see `LICENSE`.
