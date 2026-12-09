# Statement-faithfulness audit of the neural-collapse formalization

Scope: statements and definitions only (audit/skeleton/*.lean, all proofs `sorry`), compared with the arXiv TeX sources of
Fang–He–Long–Su (2101.12699), Lu–Steinerberger (2012.08465) and Zhu et al. (2105.02375), and with SOURCES.md / BLUEPRINT.md.
Nothing was compiled. One Mathlib fact is assumed without checking the library source: `Matrix.gram ℝ v i j = ⟪v i, v j⟫_ℝ`.

## 1. Verdict table (headline theorems of Main.lean)

| Theorem | Verdict | Why |
|---|---|---|
| `fang_he_long_su_theorem_1` | FAITHFUL WITH STATED DIFFERENCES | Objective, constraints, constants `C = √(E_H/E_W)`, `C' = √E_H` and the ETF notion match exactly. Lean states `↔`; the theorem text states only `⇒`. The `⇐` direction is in the SI proof ("Reversely, it is easy to verify …"), so it is supported, but the docstring does not say where it comes from. Implicit hypotheses (`K ≥ 2`, `n ≥ 1`, `E_W, E_H > 0`) are made explicit. |
| `fang_he_long_su_exists` | FAITHFUL (not a paper statement) | Existence plus the optimal value `log(1+(K-1)exp(-(K/(K-1))√(E_W E_H)))`. This is the correct value: it is the loss of the collapsed configuration. See finding 6 for a slip in the paper's own `L_0`. |
| `neural_collapse_nc1_nc2_nc3` | FAITHFUL | NC1, NC2 (equal norms, pairwise inner product `-E_H/(K-1)`, zero global mean, normalized ETF) and NC3 (`w_k = √(E_W/E_H) μ_k`) are all stated, one direction (minimizer ⇒ properties). The zero global mean is stated explicitly, which is why no centring is needed. |
| `lu_steinerberger_theorem_1` | FAITHFUL WITH STATED DIFFERENCES | The objective matches symbol for symbol (`⟪v_j, u_i⟫`), as do the unit-norm constraints and `d ≥ n-1`. `n ≥ 2` is made explicit, and it is necessary: for `n = 1` the loss is `≡ 0` and the paper's "u = v" is false. `↔` is supported by the proof ("this is the only extremal example"). |
| `zhu_et_al_theorem_3_1` | FAITHFUL WITH STATED DIFFERENCES | Every clause is present: equal row norms, `b = b·1` with `b = 0 ∨ λ_b = 0`, `h_{k,i} = √(λ_W/(λ_H n)) w_k`, `h̄_i = 0`, and the Gram identity in its scale-free entrywise form. Lean has a weaker dimension hypothesis (`d ≥ K-1` instead of `d ≥ K`; the appendix uses `d > K`) and allows `λ_b ≥ 0`. The paper's normalized ETF clause `M = (1/w*) U Wᵀ` is replaced by the scale-free form. This is the right choice, because the paper's clause is undefined/false when `W* = 0` (finding 1), but the docstring does not say so. |
| `zhu_et_al_exists` | FAITHFUL (not a paper statement) | The paper only asserts coercivity ("the global minimizer … is always finite"). The Lean statement is correct and closes the vacuity question. |
| `zhu_et_al_nontrivial` | CORRECT, NOT IN PAPER | No threshold statement appears anywhere in the paper's files. A hand computation (Section 5) confirms `W ≠ 0 ⇔ K² n λ_W λ_H < 1`, including the strict inequality at the boundary. The second clause (normalized rows form an ETF) is the paper's ETF clause in its correct domain. |

## 2. Findings, most serious first

None of the Lean statements is false or vacuous as far as I can see. All findings are about docstrings, documentation, or optional additions. The paper side has two genuine defects, which Lean correctly avoids (findings 1 and 6).

### Finding 1 (substantive, docstring): the Zhu et al. ETF clause fails in the paper when `W* = 0`; Lean silently repairs it
- **File/decl:** Main.lean `zhu_et_al_theorem_3_1` (and Regularized.lean `IsRegMinimizer.neuralCollapse`).
- **Paper:** Sections/main_results.tex, `thm:global-minima`: "the normalized matrix $\mb M := \frac{1}{w^\star} \mb U \mW^{\star\top}$ satisfies $\mb M^\top \mb M = \frac{K}{K-1}(\mb I_K - \frac1K \mb 1\mb 1^\top)$", with `w* = ‖w^{*1}‖`.
- **Lean:** the scale-free form `‖w_k‖² = ρ/K`, `⟪w_k, w_l⟫ = -ρ/(K(K-1))`, with `ρ = Σ‖w_k‖²`. This is item (d) of the appendix proof (`W W^T = ρ/(K-1)(I - 11ᵀ/K)`).
- **Why it matters:** if `K² n λ_W λ_H ≥ 1`, the unique global minimizer is `W = 0, H = 0, b = 0` (Section 5). Then `w* = 0` and the paper's `M` is undefined, so the paper's theorem as literally stated is false in that regime. A concrete instance is `K = 2, n = 1, λ_W = λ_H = λ_b = 1, d = 2`. When `W ≠ 0`, the Lean clauses imply the paper's clause: `(1/w*²) W Wᵀ` has diagonal `1` and off-diagonal entries `-1/(K-1)`, which is `K/(K-1)(I - 11ᵀ/K)`. Right-multiplying by an orthogonal `U` does not change `W Wᵀ`, so the `U` quantifier is implied. So Lean is weaker than the literal paper only where the paper is wrong. A reader comparing the docstring to the paper will not see this.
- **Fix (docstring):** add to `zhu_et_al_theorem_3_1` something like: "The paper normalizes by `w* = ‖w_1‖` and asserts `(1/w*²) W Wᵀ = K/(K-1)(I - 11ᵀ/K)`. That is meaningless when `W* = 0`, which happens exactly when `K² n λ_W λ_H ≥ 1` (`zhu_et_al_nontrivial`). We state the scale-free identity from item (d) of the appendix proof, which implies the paper's form whenever `W ≠ 0`. The rotation `U` is omitted because `(UWᵀ)ᵀ(UWᵀ) = W Wᵀ`." Also state the two deliberate generalisations in the docstring: `d ≥ K-1` (paper `d ≥ K`, appendix `d > K`) and `λ_b ≥ 0` (paper's problem statement has `λ_b > 0`, but its conclusion mentions `λ_b = 0`).

### Finding 2 (docstring overclaim): Main.lean says every problem has an existence theorem; Lu–Steinerberger has none
- **File/decl:** Main.lean module docstring: "`*_exists`: each minimisation problem has a global minimizer, so no statement is vacuous."
- **What exists:** `fang_he_long_su_exists` and `zhu_et_al_exists` only. No `lu_steinerberger_exists`, and no Lu–Steinerberger existence statement in LuSteinerberger.lean.
- **Why it matters:** the statement is still non-vacuous in substance. Under `n ≤ d+1`, `SimplexETF.exists_isSimplexETF` (with `finrank (EuclideanSpace ℝ (Fin d)) = d`) gives an ETF `M`, and the `⇐` direction of `lu_steinerberger_theorem_1` makes `(M, M)` a minimizer. But the docstring claims something the file does not contain.
- **Fix:** add `theorem lu_steinerberger_exists {n d} (hn : 2 ≤ n) (hd : n ≤ d+1) : ∃ u v : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, ‖u i‖ = 1) ∧ (∀ i, ‖v i‖ = 1) ∧ ∀ u' v', … → L u v ≤ L u' v'`, ideally with the value `n log(1+(n-1)e^{-n/(n-1)})` (already in `IsLSMinimizer.lsLoss_eq`). Optionally also add a Main-level `exists_isSimplexETF_fin : 2 ≤ K → K ≤ p+1 → ∃ M : Fin K → EuclideanSpace ℝ (Fin p), IsSimplexETF M`, so item F(iv) is visible in Main.lean. Otherwise, reword the docstring.

### Finding 3 (docstring precision): direction of the Fang and Lu–Steinerberger theorems
- **Files/decls:** Main.lean `fang_he_long_su_theorem_1`, `lu_steinerberger_theorem_1`; LayerPeeled.lean `isLPMinimizer_iff_isCollapsed`; LuSteinerberger.lean `isLSMinimizer_iff`.
- **Paper:** Fang `theo: cross-entropy balance`: "any global minimizer … obeys" (⇒ only). The converse is in 07-proofs.tex: "Reversely, it is easy to verify that \eqref{eq:lowerboundff} reduces to equality when … admits \eqref{eq:solution}. So $L_0$ is the global minimum … and \eqref{eq:solution} is the unique form for the minimizers." Lu–Steinerberger `thm:crossentropy`: "the global minimum … corresponds to the case where …" (ambiguous). The proof says "this is the only extremal example" and "equality is achieved for the simplex".
- **Lean:** `↔` in both. This is stronger than the theorem text, supported by the papers' proofs, and true.
- **Fix:** one sentence in each docstring: "The paper's theorem states `⇒`; `⇐` is the attainment step of its proof (SI, 'Reversely …')." And for Lu–Steinerberger: "the paper's 'corresponds to' is read as `↔`, as in its proof."

### Finding 4 (documentation): the SI lemma is misnumbered in BLUEPRINT.md
- **File:** BLUEPRINT.md line 8: "Lemma 1 of the SI ('lemma: to ETF')".
- **Source:** `\newtheorem{lemma}{Lemma}` is one counter for the whole document, and 04-imbalanced.tex line 68 has an active `\begin{lemma}\label{theo:to convex}` (outside the `\iffalse` block that ends at line 62). PNAS-main.out confirms this: "Proofs of Lemma 1 and Proposition 1" refers to that main-text lemma. So in the arXiv build, `lemma: to ETF` is **Lemma 2**. (The published PNAS SI may renumber it, but that is not the source that was read.)
- **Fix:** write "the SI lemma labelled `lemma: to ETF` (Lemma 2 in the arXiv build)". SOURCES.md already cites it by label and is fine.

### Finding 5 (minor, optional): no Lean link for Fang's `p = K-1` footnote construction
- **Paper:** `def: ETF` requires `P ∈ ℝ^{p×K}`, `PᵀP = I_K` (so `p ≥ K`). The footnote says "we only require $p\geq K-1$. When $p=K-1$, we can choose $\bP$ such that $[\bP^\top, \cI_K]$ is an orthogonal matrix". Read literally, this is sloppy: `PᵀP = I_K` is impossible for `p = K-1`, and `1_K` is not a unit vector. The intended meaning is orthonormal rows orthogonal to `1`.
- **Lean:** `IsSimplexETF.exists_orthonormal` assumes `K ≤ finrank E`, so it covers only the body of Definition 1. `isSimplexETF_iff_gram` covers every dimension, because any family with Gram matrix `K/(K-1)(I - 11ᵀ/K)` is an ETF in the Lean sense. So the intrinsic definition is the right one for `p = K-1`, and the theorem with `K ≤ p+1` matches the paper's standing assumption.
- **Fix:** none required. Optionally, add a sentence to the SimplexETF.lean docstring: "for `dim E = K-1` the matrix definition needs the footnote variant; we use the intrinsic definition, which is equivalent through `isSimplexETF_iff_gram`."

### Finding 6 (paper-side, outside the Lean statements; for information): Fang et al.'s `L_0` constants are off for `K ≥ 3`
- **Paper:** 07-proofs.tex sets $C_a = \exp(\sqrt{E_H E_W})$, $C_b = \exp(-\sqrt{E_H E_W}/(K-1))$. Its own equality condition is `θ_k·w_k = θ_k·w_{k'} + log(C_a(K-1)/C_b)`. At the collapsed point the logit gap is `T = (K/(K-1))√(E_W E_H)`, but `log(C_a(K-1)/C_b) = T + log(K-1)`. So for `K ≥ 3` the bound `L_0` is not attained, and "Reversely, it is easy to verify that … reduces to equality" is false with these constants. A hand computation gives `L_0 = log(1+e^{-T}) + log(K-1)/(1+e^{T})`, which is strictly smaller than the true minimum `log(1+(K-1)e^{-T})` (for example, `K=3, T=0`: `1.040 < 1.099`). The repair is to take `C_b/C_a = (K-1)e^{-T}`.
- **Lean:** unaffected. `minRisk`/`fang_he_long_su_exists` use the correct value, and the tangent bound in CrossEntropy.lean uses the correct weights (`p_k = 1/(1+(K-1)e^{-t})`). The theorem's statement is unaffected too. If SOURCES.md says the formal proof "follows" the paper's proof, it could note this correction.

### Finding 7 (paper-side typo, for SOURCES.md accuracy)
- **Paper:** in Appendix/thm_global.tex (`thm:global-minima-app`), "$\frac{1}{\norm{\mb w^\star}{2}^2} \mW^{\star\top} \mW^{\star} = \frac{K}{K-1}(\mb I_K - \ldots)$" is dimensionally wrong (`d×d` on the left, `K×K` on the right). The main-text version (`M = (1/w*) U W*ᵀ`, `MᵀM = (1/w*²) W W*ᵀ`) is correct. SOURCES.md reproduces the appendix form without comment.
- **Fix:** add "(sic; the appendix has `WᵀW`, which should be `W Wᵀ` as in the main text)" to SOURCES.md.

## 3. Hypothesis comparison tables (item C)

### Fang–He–Long–Su, Theorem 1 vs `fang_he_long_su_theorem_1`

| Hypothesis | Paper | Lean | Effect |
|---|---|---|---|
| balanced `n_k = n` | explicit ("In the balanced case") | built in (`Fin K → Fin n → …`) | same |
| `p ≥ K-1` | explicit standing assumption of the section ("Throughout this section, we assume $p \ge K-1$") | `K ≤ p + 1` | same (equivalent over ℕ) |
| `K ≥ 2` | implicit (`K/(K-1)` in Def. 1, `C_c` in proof) | `2 ≤ K` | same; necessary (for `K = 1` the loss is `≡ 0`) |
| `n ≥ 1` | implicit | `1 ≤ n` | same; needed so that `1/n` is not junk and `W` is determined by `H` |
| `E_W, E_H > 0` | implicit (`C = √(E_H/E_W)`, `C_e`) | `0 < EW`, `0 < EH` | same |
| no bias | explicit (model has `W h`) | `lpObjective` has no bias | same (LayerPeeled.lean also gives a bias version, which is extra) |
| conclusion direction | ⇒ | ↔ | Lean stronger; converse from the proof |

### Lu–Steinerberger, Theorem 1 vs `lu_steinerberger_theorem_1`

| Hypothesis | Paper | Lean | Effect |
|---|---|---|---|
| `d ≥ n-1` | explicit | `n ≤ d + 1` | same |
| `‖u_i‖ = ‖v_i‖ = 1` | explicit constraint | `hu`, `hv`, and the competitors `u', v'` are unit | same |
| `n ≥ 2` | implicit (`-1/(n-1)`) | `2 ≤ n` | same; necessary (the `n = 1` statement is false) |
| no bias | explicit ("We drop the bias") | none | same |
| direction | "corresponds to" (↔ per proof) | ↔ | same |

### Zhu et al., Theorem 3.1 vs `zhu_et_al_theorem_3_1`

| Hypothesis | Paper | Lean | Effect |
|---|---|---|---|
| dimension | `d ≥ K` (main text), `d > K` (appendix) | `K ≤ d + 1` (`d ≥ K-1`) | Lean **weaker hypothesis → stronger theorem**; true because an ETF exists in dimension `K-1` |
| balanced | explicit | built in | same |
| `λ_W, λ_H > 0` | explicit (problem.tex: `\lambdaW,\lambdaH,\lambdab>0`) | `0 < lW`, `0 < lH` | same |
| `λ_b` | `> 0` in the problem statement, but the conclusion says "either $b^\star = 0$ or $\lambdab=0$" | `0 ≤ lb` | Lean slightly more general; consistent with the conclusion's own wording |
| `K ≥ 2` | implicit (`K/(K-1)`) | `2 ≤ K` | same |
| `n ≥ 1` | implicit | `1 ≤ n` | same (`1/n` in `√(λ_W/(λ_H n))`) |
| global minimizer | "any global minimizer" | `hmin : ∀ W' H' b', f W H b ≤ f W' H' b'` | same |
| `W* ≠ 0` | implicit in the normalization `1/w*` | not assumed | Lean covers `W = 0` (finding 1) |

## 4. Checked and found correct

- **Theorem numbers.** Fang: `theo: cross-entropy balance` is the first `theorem` environment. "Finding" (`theorem*`) has its own counter, `corollary`/`remark` share the theorem counter but none precede it, and PNAS-main.out bookmark "Proofs of Theorem 1 and Proposition 2" confirms → **Theorem 1**. `def: ETF` is the first `definition` → **Definition 1**. Lu–Steinerberger: `thm:crossentropy` is the first environment on the theorem counter (`prop`, `estimate`, `corollary`, `defn` share it; none earlier) → **Theorem 1**. Zhu: `\newtheorem{theorem}{Theorem}[section]` in qq_defs.tex, "Main Theoretical Results" is section 3 of main.tex, and `thm:global-minima` is the first environment there → **Theorem 3.1**. All Lean docstrings and SOURCES.md cite these correctly.
- **Fang objective.** `1/N` with `N = n_1+…+n_K = Kn` (01-intro.tex) = `1/(K n)` ✓. Cross-entropy `-log(exp z(k)/Σ exp z(k'))` with `z = W h_{k,i}`, `z(j) = w_jᵀ h` ✓ (`⟪W j, H k i⟫`; the real inner product is symmetric). Constraints `(1/K)Σ‖w_k‖² ≤ E_W`, `(1/K)Σ_k (1/n)Σ_i ‖h_{k,i}‖² ≤ E_H` ✓. `\theta`/`\Theta` are macros for `h`/`H` and `\Etheta` for `E_H`. Class index `k` outer, example `i` inner ✓.
- **Fang conclusion.** `h = C w = C' m`, `C = √(E_H/E_W)`, `C' = √E_H` ✓. The Lean RHS determines `W` (`W k = √E_W M k`) because `n ≥ 1` and `E_H/E_W > 0` ✓.
- **`IsSimplexETF`** (unit norm, off-diagonal `-1/(K-1)`). This equals the Gram matrix `K/(K-1)(I - 11ᵀ/K)` of the columns of `√(K/(K-1)) P(I - 11ᵀ/K)` with `PᵀP = I`: diagonal `K/(K-1)(1-1/K) = 1`, off-diagonal `-1/(K-1)` ✓. It matches Fang Def. 1, Zhu Appendix/basics.tex `def:simplex-ETF` (same matrix, `d ≥ K`), and Lu–Steinerberger's usage ("$\langle u_i, u_j\rangle = -1/(n-1)$ … characterizes the simplex"). The connecting statements are present: `isSimplexETF_iff_gram`, `isSimplexETF_of_orthonormal`, `IsSimplexETF.exists_orthonormal` (for `K ≤ dim E`), `exists_isSimplexETF_iff` (existence ⇔ `K ≤ dim E + 1`), and `IsRegMinimizer.gram_eq` (Zhu's Gram identity in matrix form). Docstrings agree with the statements.
- **Junk values under the stated hypotheses.** `K ≥ 2` gives `K - 1 ≠ 0`. `n ≥ 1` gives `1/n` and `1/(K n)` well-defined. `E_W, E_H, λ_W, λ_H > 0` give positive square-root and division arguments. Index types are nonempty, and the softmax denominators are positive, so `log` is applied to positive numbers. In `zhu_et_al_nontrivial`, `1/√(ρ/K)` is used only under `0 < ρ`. No hypothesis set is contradictory: all are realised, for example `K = 2, n = 1, p = 1`.
- **Non-vacuity.** `fang_he_long_su_exists` (with the optimal value) and `zhu_et_al_exists` are stated in Main.lean. General versions: `exists_isLPMinimizer`, `exists_isRegMinimizer`, `exists_isSimplexETF`. Lu–Steinerberger: see finding 2.
- **NC1–NC3** (`neural_collapse_nc1_nc2_nc3`). Class mean `μ_k = (1/n)Σ_i h_{k,i}` ✓. NC1 `h_{k,i} = μ_k` ✓. NC2 `‖μ_k‖ = √E_H`, `⟪μ_k, μ_l⟫ = -E_H/(K-1)` (so the cosine is `-1/(K-1)`), `Σ_k μ_k = 0` (global mean zero, so Papyan's centring is the identity), and `μ/√E_H` is a simplex ETF ✓. NC3 `w_k = √(E_W/E_H) μ_k`, a positive multiple ✓. All are consistent with the collapsed form. A specialist would accept this as NC1–NC3 for this model.
- **Lu–Steinerberger objective.** `Σ_i log(Σ_j e^{⟨v_j,u_i⟩}/e^{⟨v_i,u_i⟩})`, eq. `eq:varp`, matched exactly, including the orientation `⟪v j, u i⟫` ✓.
- **Zhu objective** (`eq:obj`). `1/(Kn) Σ_k Σ_i L_CE(W h_{k,i} + b, y_k) + (λ_W/2)‖W‖_F² + (λ_H/2)‖H‖_F² + (λ_b/2)‖b‖²`, with `‖W‖_F² = Σ_k‖w_k‖²` (rows), `‖H‖_F² = Σ_{k,i}‖h_{k,i}‖²`, and the bias added per logit `⟪w_j,h⟫ + b_j` ✓ (`ufmObjective`, `regObj`).
- **Zhu clauses.** Equal row norms ⇔ `‖w_k‖² = ρ/K` ✓. `b* = b*·1` with `b* = 0 ∨ λ_b = 0` ✓. `h_{k,i} = √(λ_W/(λ_H n)) w_k` ✓ (Lean `lW / (lH * n)`). `h̄_i = (1/K)Σ_j h_{j,i} = 0` ⇔ `Σ_k H k i = 0` ✓. The Gram identity is entrywise in Main.lean and as a matrix in `IsRegMinimizer.gram_eq`. The docstring's "(that is, W Wᵀ = (ρ/(K-1))(I - (1/K)𝟙𝟙ᵀ))" is accurate. Direction: the paper and Lean both state minimizer ⇒ structure only.
- **Value functions.** `minRisk K E_W E_H = log(1+(K-1)exp(-(K/(K-1))√(E_W E_H)))` is the cross-entropy of the collapsed configuration (logit gap `√(E_W E_H)(1 + 1/(K-1))`) ✓. `regValue K n λ_W λ_H a h = minRisk K (a/K) (h/(Kn)) + …` has exponent `-√(ah/n)/(K-1)`, as its docstring says ✓.
- **SOURCES.md.** Its descriptions of the three models, conditions and conclusions match the TeX, apart from the notes in findings 4, 6 and 7. Its claim that Lean uses `d ≥ K-1` and `λ_b ≥ 0` is accurate.

## 5. Hand check of `zhu_et_al_nontrivial` / `IsRegMinimizer.pos_iff`

The paper does not state this result. I searched Sections/ and Appendix/thm_global.tex, thm_landscape.tex and app_main.tex. The appendix only argues that `ρ` is finite, from `ξ → ∞`, and never discusses `ρ = 0`.

Let `a = ‖W‖_F²`, `h = ‖H‖_F²`. Every point satisfies `f ≥ regValue(a,h)` (`regValue_le_regObj`), and collapsed points with zero bias attain it, so the minimum of `f` is the minimum of `regValue` over `a, h ≥ 0`.
With `s = √(ah)`, `minRisk K (a/K)(h/(Kn)) = log(1+(K-1)e^{-u})` where `u = s/((K-1)√n)`. For fixed `s`, AM–GM gives `(λ_W/2)a + (λ_H/2)h ≥ √(λ_Wλ_H)·s`, with equality iff `λ_W a = λ_H h`. So the reduced function is
`φ(u) = log(1+(K-1)e^{-u}) + β u`, with `β = (K-1)√(n λ_W λ_H)` and `u ≥ 0`.
`φ''(u) = (K-1)e^{-u}/(1+(K-1)e^{-u})² > 0`, so `φ` is strictly convex, and `φ'(0) = -(K-1)/K + β`.
- If `K² n λ_W λ_H < 1`, then `β < (K-1)/K`, so `φ'(0) < 0`. The unique minimizer has `u* > 0`, hence `s > 0` and `a > 0`.
- If `K² n λ_W λ_H ≥ 1`, then `φ'(0) ≥ 0`. By strict convexity `u = 0` is the unique minimizer, so `s = 0`. With `λ_W a = λ_H h` (balance) this forces `a = h = 0`. At the boundary `K² n λ_W λ_H = 1` the minimizer is still unique at `0`, so the strict `<` in the Lean statement is right.

Hence `0 < Σ‖w_k‖² ⇔ K² n λ_W λ_H < 1` holds. The second clause follows from the theorem's own clauses: with `‖w_k‖ = √(ρ/K)` and `⟪w_k,w_l⟫ = -ρ/(K(K-1))`, the normalized rows have unit norm and inner product `-1/(K-1)`. I see no reason it could be false. The same computation is what makes finding 1 a real defect of the paper's statement.

## Follow-up audit (after fixes)

Read: final `NeuralCollapse/*.lean` (statements and docstrings only), `audit/sig_diff_after_polish.txt`, SOURCES.md, BLUEPRINT.md. Nothing compiled.
Earlier findings 1–5 and 7 are applied as suggested. BLUEPRINT.md line 8 now cites the lemma by label, and SOURCES.md line 47 has the "(sic)" note.

### (a) New statements: PASS

**`lu_steinerberger_exists`**
- It states: there exist unit `u, v : Fin n → ℝ^d` that minimise `L` among unit pairs, and `L(u,v) = n log(1 + (n-1) exp(-n/(n-1)))`.
- Check against the paper (v10.tex, proof of `thm:crossentropy`). At `u = v =` simplex ETF, the paper notes that "$U = 0 = V$". The paper's bound is `n log[1+(n-1) exp((1/n)(⟨V,U⟩/(n-1) - (n/(n-1)) Σ⟨v_i,u_i⟩))]`. With `U = V = 0` and `Σ⟨u_i,u_i⟩ = n`, the exponent is `-n/(n-1)`.
- Direct check: `L = Σ_i log(1 + Σ_{j≠i} e^{⟨u_j - u_i, u_i⟩}) = n log(1 + (n-1)e^{-1/(n-1) - 1})`, which is the same value.
- Check against `minRisk` with `E_W = E_H = 1`, `K = n`: `ceFloor n (n/(n-1)·√1) = log(1+(n-1)e^{-n/(n-1)})`. Since `lsLoss = n · risk`, the value is `n` times this. ✓
- The docstring makes no claim about the paper. It is accurate.

**`exists_isSimplexETF_fin_iff`**
- It states: for `K ≥ 2`, an ETF of `K` vectors exists in ℝ^p iff `K ≤ p+1`.
- `K=2, p=1`: `{1, -1}` are unit vectors with inner product `-1 = -1/(2-1)`, and `2 ≤ 2`. Both sides are true ✓.
- `K=3, p=1`: unit vectors in ℝ are `±1`, so pairwise products are `±1`, never `-1/2`. No ETF exists, and `3 ≤ 2` is false. Both sides are false ✓.
- (Also `p = 0`: ℝ^0 has no unit vector, and `2 ≤ 1` is false ✓.)
- The docstring matches the statement.

### (b) Added docstring sentences: PASS (one wording nit)

| Claim (Main.lean unless noted) | TeX support |
|---|---|
| Fang: "the theorem … states `⇒` ('any global minimizer obeys …')" | 03-balanced.tex: "any global minimizer $\bW^\star \equiv \ldots$ of \eqref{eq: NN simplified model} with the cross-entropy loss obeys" ✓ |
| Fang: converse is the attainment step ("Reversely, it is easy to verify …") | 07-proofs.tex: "Reversely, it is easy to verify that \eqref{eq:lowerboundff} reduces to equality when $(\bTheta, \bW)$ admits \eqref{eq:solution}." ✓ (See earlier finding 6: with the paper's literal `C_a, C_b` this sentence is false for `K ≥ 3`. Citing it as the source of `⇐` is still accurate.) |
| Fang: "`p ≥ K - 1` is the standing assumption of its balanced section" | 03-balanced.tex, first paragraph: "Throughout this section, we assume $p \ge K-1$ unless otherwise specified." ✓ |
| Fang: `K ≥ 2`, `n ≥ 1`, `E_W, E_H > 0` implicit | No explicit statement in the TeX; used through `K/(K-1)`, `C=\sqrt{\Etheta/\Ew}` ✓ |
| LS: "the global minimum 'corresponds to the case where' …"; read as ↔ "as in its proof" | v10.tex `thm:crossentropy`: "the global minimum of the problem corresponds to the case where $\{u_i\}$ form a simplex equiangular tight frame and $u_i = v_i$". Proof: "We will now argue that this is the only extremal example." ✓ |
| LS: for `n = 1` the objective is identically 0 | `log(e^{x}/e^{x}) = 0` ✓ (math, not a paper claim) |
| Zhu: "the paper assumes d ≥ K (d > K in its appendix)" | main_results.tex: "the feature dimension $d$ is no smaller than the number of classes $K$, i.e. $d\ge K$". thm_global.tex: "the feature dimension $d$ is larger than the number of classes $K$, i.e., $d> K$" ✓ |
| Zhu: "the paper takes λ_b > 0" | problem.tex: "$\lambdaW,\lambdaH,\lambdab>0$ are the penalty parameters for the weight decay" ✓. Optional addition: the theorem's own wording "either $b^\star = 0$ or $\lambdab=0$" already contemplates `λ_b = 0`. |
| Zhu: "item (d) of the paper's appendix proof" | thm_global.tex: "(d) $\mb W \mb W^\top = \frac{\rho }{K-1} ( \mb I_K - \frac{1 }{K} \mb 1_K \mb 1_K^\top )$" ✓ |
| Zhu: paper asserts `(1/w⋆²) W Wᵀ = …` for `(1/w⋆) U Wᵀ`, any orthogonal `U` | main_results.tex: "for any $\mb U\in \bb R^{d \times d}$ with $\mb U^\top \mb U = \mb I_d$, the normalized matrix $\mb M := \frac{1}{w^\star} \mb U \mW^{\star\top}$ satisfies $\mb M^\top \mb M = \ldots$". Here `MᵀM = (1/w⋆²) W Wᵀ` ✓ |
| Zhu: "`W = 0` … is the minimizer exactly when `K² n λ_W λ_H ≥ 1` (`zhu_et_al_nontrivial`)" | Not a paper claim. It is correctly attributed to `zhu_et_al_nontrivial` and true (Section 5). **Nit:** "the minimizer" suggests uniqueness, but for `λ_b = 0` the minimizers are `(0, 0, c·𝟙)` for every `c`. Suggested wording: "which happens at every global minimizer exactly when …". |
| Zhu nontrivial: "(Not in the paper.)" | ✓ (no such statement in the paper's files) |
| LayerPeeled `isLPMinimizer_iff_isCollapsed`, LuSteinerberger `isLSMinimizer_iff` | Same claims as above ✓ |
| SimplexETF module: the matrix definition needs `dim E ≥ K`; for `dim E = K-1` (footnote) the intrinsic definition is the right notion, equivalent to the Gram identity in every dimension | 01-intro.tex `def: ETF`: "($p\ge K$)", with footnote "we only require $p\geq K-1$" ✓ |

### (c) Removed hypotheses: PASS (both statements remain true)

**`IsCollapsed.risk_eq` without `0 ≤ EH`** (it keeps `2 ≤ K`, `Nonempty κ`, `0 ≤ EW`).
- If `EH < 0`, then `√EH = 0` in Lean, so `H = 0`. All logits equal `c`, every `ce = log K`, and `risk = log K`.
- On the other side, `EW·EH ≤ 0` gives `√(EW·EH) = 0`, so `minRisk = ceFloor K 0 = log K` (`ceFloor_zero`). The two sides agree.
- If `EH ≥ 0`, this is the original case. There `√(EW·EH) = √EW·√EH` holds whenever `EW ≥ 0`, whatever the sign of `EH`.
- `0 ≤ EW` is genuinely needed and was kept. Counterexample without it: with `EW, EH < 0`, `W = H = 0` gives `risk = log K`, but `√(EW·EH) > 0` makes `minRisk < log K`.

**`IsRegMinimizer.balance` without `0 < λ_W`, `0 < λ_H`.**
- For `t > 0`, `(tW, H/t, b)` has the same logits, because `⟪tW_j, h/t⟫ = ⟪W_j, h⟫`. So `g(t) := f(tW, H/t, b) - f(W,H,b) = (λ_W a/2)(t²-1) + (λ_H h/2)(t^{-2}-1)` satisfies `g ≥ 0` and `g(1) = 0`.
- `g` is differentiable at the interior point `t = 1`, so `g'(1) = λ_W a - λ_H h = 0`.
- No sign condition on `λ_W, λ_H` is used, and nothing depends on `K` or on `κ` being nonempty.
- For signs where no minimizer exists (for example `λ_W < 0`), the statement is vacuously true.

### (d) Remaining overclaims: NEEDS CHANGE (minor, one place)

- **Regularized.lean `IsRegMinimizer.pos_iff`.** The docstring says "…; otherwise `W = 0` and `H = 0`", but the statement is only `0 < Σ‖W k‖² ↔ K² n λ_W λ_H < 1`. The fact itself is true: from `¬(0 < ρ)` we get `W = 0`, and balance then gives `H = 0`. But `H = 0` is not part of this theorem. Fix: either append `"(H = 0 then follows from IsRegMinimizer.balance)"`, or extend the statement with `∧ (1 ≤ K² n λ_W λ_H → (∀ k, W k = 0) ∧ ∀ k i, H k i = 0)`. Optionally add "(not in the paper)" here as in Main.lean.
- The Main.lean "the minimizer" wording nit from (b).
- Everything else checked has no overclaim: the six module docstrings, every theorem docstring in Main.lean, and the CrossEntropy remark "with `C_a, C_b` encoding `t`". The paper's inequality holds for arbitrary `C_a, C_b`, and `C_b/C_a = (K-1)e^{-t}` encodes `t`.

## Record of statement changes made after the audit (written by the formalizer, 2026-12-09; not by the auditor)

`audit/skeleton_as_audited/` is the proof-free skeleton exactly as the auditor read it (82 declarations).
`audit/skeleton/` is the current frozen reference (84 declarations; not distributed); the frozen-statement check and the
elaborated-signature check compare against it.
The differences between the two are listed here in full. None of them comes from an audit finding that a statement was wrong; items 1–3
come from the lint clean-up pass that followed the audit, item 4 from audit finding 2. The elaborated-signature diff of the proved files
against the audited skeleton is kept in `audit/sig_diff_after_polish.txt` (6 hunks, all listed below).

1. `NeuralCollapse.IsCollapsed.risk_eq` (LayerPeeled.lean): the hypothesis `(hEH : 0 ≤ EH)` was removed because the proof never used it
   (Lean's unused-variable linter). Before: `(hc) (hK) [Nonempty κ] (hEW : 0 ≤ EW) (hEH : 0 ≤ EH) (c : ℝ) : risk W H (fun _ => c) = minRisk K EW EH`.
   After: the same without `hEH`. The new statement has one hypothesis fewer, so it implies the old one. It is still true: for `EH < 0`,
   `√EH = 0`, hence `H = 0` and the risk is `log K`, and `√(EW·EH) = 0` gives `minRisk = log K` (follow-up audit, item (c)).
2. `NeuralCollapse.IsRegMinimizer.balance` (Regularized.lean): the hypotheses `(hlW : 0 < lW) (hlH : 0 < lH)` were removed for the same
   reason. Before: `(hmin) (hlW) (hlH) : lW * ∑ k, ‖W k‖² = lH * ∑ k, ∑ i, ‖H k i‖²`. After: `(hmin) : …` with the same conclusion. The new
   statement implies the old one. It is still true: the rescaling `(tW, H/t)` leaves the risk unchanged, so
   `g(t) = (lW·a/2)(t²−1) + (lH·h/2)(t⁻²−1) ≥ 0 = g(1)` and `g'(1) = lW·a − lH·h = 0`, with no sign condition on `lW`, `lH`
   (follow-up audit, item (c)).
3. An unused instance argument `[DecidableEq ι]` (and, for one theorem, `[Fintype κ]`) was dropped by `omit … in` from five frozen
   theorems: `ce_eq_log_sum_sub`, `IsCollapsed.feasible`, `IsCollapsed.feature_eq_smul_classifier` (also `[Fintype κ]`),
   `lsLoss_eq_card_mul_risk`, `IsRegMinimizer.balance`. Each new statement implies the old one.
4. Two theorems were added to `Main.lean` after audit finding 2: `lu_steinerberger_exists` and `exists_isSimplexETF_fin_iff`
   (checked in the follow-up audit, item (a)).

Effect on the headline theorems: none of the statements in `Main.lean` that were audited changed (their elaborated signatures are
identical to the audited skeleton). Every change above removes a hypothesis, so nothing downstream relies on a weakened lemma; the call
sites in LayerPeeled, LuSteinerberger and Regularized were updated by deleting the corresponding argument, and the whole project was
rebuilt from scratch afterwards.
