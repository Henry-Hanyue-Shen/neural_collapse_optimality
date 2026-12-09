# Sources and choice of statement

All statements below were read from the arXiv TeX sources on 2026-12-09 (arXiv:2101.12699v3, arXiv:2012.08465 as current on that
date, arXiv:2105.02375v1; file names below are those of the arXiv e-print archives).
Theorem numbers are as they appear in those sources (counted from the `\newtheorem` declarations and the order of the environments).

## Stage 1: norm-constrained cross-entropy

### Chosen: Fang, He, Long, Su, "Exploring deep neural networks via layer-peeled model: Minority collapse in imbalanced training", PNAS 2021, arXiv:2101.12699

- Model (`02-model.tex`, eq. `eq: NN simplified model`, the Layer-Peeled Model):
  minimise `(1/N) Σ_k Σ_i L(W h_{k,i}, y_k)` subject to `(1/K) Σ_k ‖w_k‖² ≤ E_W` and `(1/K) Σ_k (1/n_k) Σ_i ‖h_{k,i}‖² ≤ E_H`.
  Biases are omitted. Balanced case: `n_k = n`.
- Standing assumption of the balanced section (`03-balanced.tex`): `p ≥ K - 1`.
- **Theorem 1** (`\label{theo: cross-entropy balance}`, first `theorem` environment of the paper): in the balanced case any global minimizer
  of the model with the cross-entropy loss obeys `h*_{k,i} = C w*_k = C' m*_k` for all `i, k`, with `C = √(E_H/E_W)`, `C' = √E_H`,
  and `[m*_1, …, m*_K]` a K-simplex ETF (Definition 1).
- **Definition 1** (`\label{def: ETF}`, `01-intro.tex`): a K-simplex ETF is the set of columns of `M = √(K/(K-1)) P (I_K - (1/K) 1 1ᵀ)` with
  `P ∈ ℝ^{p×K}`, `PᵀP = I_K` (`p ≥ K`); footnote: only `p ≥ K - 1` is needed.
- Proof (SI, `07-proofs.tex`, subsection "Balanced Case"): weighted Jensen for `log` with constants `C_a, C_b`, then `2ab ≤ a² + b²`,
  then the two constraints; equality conditions; SI Lemma (`\label{lemma: to ETF}`) turns them into the ETF structure. The proof also
  states that the configurations of the theorem attain the bound `L_0`; with the constants as printed this fails for `K ≥ 3` (README,
  section 2.1, item 1).
- Versions (checked 2026-12-09, notes in `evidence/litcheck/fang_versions.md`). The TeX above is arXiv v3 (8 Sep 2021), the last of three
  arXiv versions. The constants `C_a`, `C_b` of the cross-entropy proof are the same in v1, v2 and v3, and in the published PNAS SI
  Appendix (`pnas.2103091118.sapp.pdf`, 23 pages, doi:10.1073/pnas.2103091118): section "A.1. Proofs of Theorem 1 and Proposition 2", p. 2, sets `C_a := exp(√(E_H E_W))` and
  `C_b := exp(-√(E_H E_W)/(K-1))`; the equality condition is on p. 3, line 25; the lemma labelled `lemma: to ETF` in the TeX is
  **Lemma 1** of the published SI (p. 3). The proof of Theorem 3 (contrastive loss, p. 6) sets `C_b := (K-1) exp(-√(E_H E_W))`.

Why this one: it is the only norm-constrained source whose theorem contains all three properties NC1–NC3 (several examples per class,
so within-class collapse is a real statement), its constraints are inequalities (the standard optimisation form), and its proof is a chain of
elementary inequalities whose equality cases are written out. The formal proof follows it, with the weighted Jensen step phrased as a tangent
bound (BLUEPRINT.md, Lemma A).

### Also obtained as a corollary: Lu, Steinerberger, "Neural collapse with cross-entropy loss", arXiv:2012.08465

- **Theorem 1** (`\label{thm:crossentropy}`): minimise `L(u,v) = Σ_i log(Σ_j e^{⟨v_j,u_i⟩} / e^{⟨v_i,u_i⟩})` over `u_i, v_i ∈ ℝ^d`, `‖u_i‖ = ‖v_i‖ = 1`,
  `i = 1..n`. If `d ≥ n - 1`, the global minimum corresponds to `{u_i}` forming a simplex equiangular tight frame and `u_i = v_i` for all `i`.
- One feature per class, so there is no NC1 statement. The paper's uniqueness argument goes through a Kronecker-product eigenvalue bound;
  here the theorem follows from the layer-peeled bound and equality case with `n = 1`, `E_W = E_H = 1` (unit vectors are feasible, and the
  minimum over the smaller feasible set is the same). The theorem needs `n ≥ 2` (for `n = 1` the loss is identically `0`); the paper leaves this implicit.

### Downloaded, not used: E, Wojtowytsch, arXiv:2012.05420 (only its source was fetched; it was not read in detail).

## Stage 2: weight decay

### Chosen: Zhu, Ding, Zhou, Li, You, Sulam, Qu, "A Geometric Analysis of Neural Collapse with Unconstrained Features", NeurIPS 2021, arXiv:2105.02375

- Objective (`Sections/problem.tex`, eq. `eq:obj`):
  `f(W,H,b) = (1/(Kn)) Σ_k Σ_i L_CE(W h_{k,i} + b, y_k) + (λ_W/2)‖W‖_F² + (λ_H/2)‖H‖_F² + (λ_b/2)‖b‖²`, `λ_W, λ_H, λ_b > 0`.
- **Theorem 3.1** (Global Optimality Conditions, `\label{thm:global-minima}`, first theorem of Section 3): assume `d ≥ K` and balanced classes.
  Any global minimizer satisfies `‖w^1‖ = … = ‖w^K‖ =: w*`, `b* = b* 1`, `h*_{k,i} = √(λ_W/(λ_H n)) w*^k`, `h̄*_i = (1/K) Σ_j h*_{j,i} = 0`,
  where either `b* = 0` or `λ_b = 0`, and `(1/w*) U W*ᵀ` has Gram matrix `K/(K-1) (I_K - (1/K) 1 1ᵀ)` for every orthogonal `U`.
  The appendix restatement (`Appendix/thm_global.tex`) assumes `d > K` and writes the Gram identity as `(1/‖w*‖²) W*ᵀ W* = K/(K-1)(I_K - (1/K) 1 1ᵀ)` (sic: the dimensions only match for `W* W*ᵀ`, as in the main text); item (d) of its proof gives the
  scale-free form `W Wᵀ = (ρ/(K-1)) (I_K - (1/K) 1 1ᵀ)` with `ρ = ‖W‖_F²`.
- Proof in the appendix: first-order balance `WᵀW = (λ_H/λ_W) H Hᵀ` at critical points, the per-example bound with a free constant `c_1`,
  equality conditions, then a continuity argument for the scalar function `ξ(ρ)`.

- Versions (checked 2026-12-09, notes in `evidence/litcheck/zhu_versions.md`). The TeX above is arXiv v1, the only arXiv version. The
  NeurIPS 2021 proceedings version (Advances in Neural Information Processing Systems 34, 2021, main paper p. 5, and its supplement) changes the dimension hypothesis of
  Theorem 3.1 to `d ≥ K - 1` and the remark to "necessary … if `K > d + 1`". It keeps the normalisation by `w*` with no condition on
  `λ_W λ_H`, the hypothesis `λ_b > 0`, and the `W*ᵀW*` form in the supplement's restatement.

How it is formalized: the scale-free form (it also covers the case `W = 0`, where dividing by `w*` is meaningless). The proof does not use
the gradient of `f` or its critical-point equations: a global minimizer attains the layer-peeled lower bound for its own energies, because the
neural-collapse configuration with the same Frobenius norms and zero bias is a competitor; the balance `λ_W‖W‖² = λ_H‖H‖²` comes from
global minimality along the rescaling `(tW, H/t)` (one-variable calculus in `t`). Existence of a global minimizer is proved (compactness for
the two-variable value function), and the threshold `K² n λ_W λ_H < 1` for `W ≠ 0` is added.
The dimension hypothesis used is `d ≥ K - 1`, as in the NeurIPS version (arXiv v1 has `d ≥ K`), and `λ_b ≥ 0` is allowed.

### Not chosen for stage 2: the MSE versions (Mixon, Parshall, Pi, arXiv:2011.11619, source fetched but not read in detail; Zhou et al. not fetched). The weight-decay
cross-entropy theorem was preferred because it reuses the whole stage-1 chain.

## Later literature consulted for section 2.1 of the README (2026-12-09)

- Hong, Ling, "Neural Collapse for Unconstrained Feature Model under Cross-entropy Loss with Imbalanced Data", arXiv:2309.09725v2
  (arXiv TeX source of v2, read directly). Same objective and normalisation as Zhu et al., with `d ≥ K` and positive
  `λ_W, λ_H, λ_b`. **Theorem 3.1(c)** (`\label{thm:main1}`, first theorem of Section 3), balanced case: the mean prediction matrix is
  `a (K I_K - J_K)`, `b = 0`, with `a = 0` if `N λ_Z ≥ √(N/K)` and `a = (1/K) log(√K/(√N λ_Z) - K + 1)` otherwise, where
  `λ_Z = √(λ_W λ_H)`. With `N = Kn` the first condition is `K² n λ_W λ_H ≥ 1`, the threshold of `zhu_et_al_nontrivial`.
  The journal version was not opened.
- The other papers (Thrampoulidis et al. arXiv:2208.05512; Zhou et al. arXiv:2203.01238 and arXiv:2210.02192; Tirer and Bruna
  arXiv:2202.08087; Dang et al.; Garrod and Keating; and others) were read by the literature-check agent only; what each says, with
  locations and the conversions between normalisations, is in `evidence/litcheck/later_literature.md`.
