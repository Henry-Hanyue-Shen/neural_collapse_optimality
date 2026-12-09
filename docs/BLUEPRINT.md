# Blueprint: neural collapse global optimality in Lean 4

Notation. `ι` = classes, `K = card ι ≥ 2`. `κ` = examples per class, `n = card κ ≥ 1`. `E` = real inner
product space. `w_k = W k`, `h_{k,i} = H k i`, bias `b : ι → ℝ`. `⟨·,·⟩` inner product.
`z^{k,i}_j = ⟨w_j, h_{k,i}⟩ + b_j` (`logits W b (H k i) j`).

Sources (statements read from the arXiv TeX sources: arXiv:2101.12699v3, arXiv:2012.08465 as current on 2026-12-09, arXiv:2105.02375v1):
- [FHLS] Fang, He, Long, Su, arXiv:2101.12699 (PNAS 2021), Theorem 1 + SI proof, and the SI lemma labelled `lemma: to ETF` (Lemma 1 of the published SI Appendix).
- [LS] Lu, Steinerberger, arXiv:2012.08465, Theorem 1.
- [Z] Zhu, Ding, Zhou, Li, You, Sulam, Qu, arXiv:2105.02375 (NeurIPS 2021), Theorem 3.1 + appendix proof.

One lemma chain (A–G) proves all three theorems.

## Definitions

- `ce z k = -log(exp(z_k) / Σ_j exp(z_j)) = log(Σ_j exp z_j) - z_k = log(1 + Σ_{j≠k} exp(z_j - z_k))`.
- `margin z k = z_k - (K-1)^{-1} Σ_{j≠k} z_j`.
- `ceFloor K t = log(1 + (K-1) e^{-t})`, `ceSlope K t = (K-1)e^{-t} / (1 + (K-1)e^{-t})`  (so `0 < ceSlope < 1` for `K ≥ 2`).
- `risk W H b = (K n)^{-1} Σ_k Σ_i ce z^{k,i} k`.
- `Feasible`: `K^{-1} Σ_k ‖w_k‖² ≤ E_W` and `K^{-1} Σ_k n^{-1} Σ_i ‖h_{k,i}‖² ≤ E_H`.
- `s0 = (K/(K-1)) √(E_W E_H)`, `minRisk K E_W E_H = ceFloor K s0`.
- Simplex ETF `M`: `‖M_k‖ = 1`, `⟨M_k, M_l⟩ = -1/(K-1)` for `k ≠ l`.

## Lemma A (tangent bound; file CrossEntropy)

For all `z`, `k`, `t`:  `ce z k ≥ ceFloor K t - ceSlope K t · (margin z k - t)`, with equality iff `z_k - z_j = t` for all `j ≠ k`.

Proof. Put `D = 1 + (K-1)e^{-t} > 0`, weights `p_k = 1/D`, `p_j = e^{-t}/D` for `j ≠ k`; they are positive and sum to 1.
Weighted Jensen for the strictly concave `log` on `(0,∞)` with points `x_j = e^{z_j}/p_j`:
`log(Σ_j p_j x_j) ≥ Σ_j p_j log x_j`, equality iff all `x_j` are equal
(Mathlib: `StrictConcaveOn.map_sum_eq_iff` / `ConcaveOn.le_map_sum` with `strictConcaveOn_log_Ioi`, or
`Real.geom_mean_le_arith_mean_weighted` and `Real.geom_mean_eq_arith_mean_weighted_iff'`).
Left side is `log Σ_j e^{z_j}`. Right side is `Σ_j p_j z_j - Σ_j p_j log p_j`. Then
`Σ_j p_j z_j - z_k = -(1-p_k) z_k + (e^{-t}/D) Σ_{j≠k} z_j = -ceSlope · margin`, because `1 - p_k = ceSlope` and `e^{-t}/D = ceSlope/(K-1)`;
`-Σ_j p_j log p_j = (1/D) log D + ceSlope·(t + log D) = log D + ceSlope·t`.
Equality: `e^{z_k} D = e^{z_j} D e^{t}` for all `j ≠ k`, i.e. `z_k - z_j = t`.

Also needed: `ce z k = ceFloor K t` when `z_k - z_j = t` for all `j ≠ k` (direct computation); `ceFloor K 0 = log K`; `ceFloor` antitone.

## Lemma B (sum of margins over the classes; file LayerPeeled)

For each `i`, with `h̄_i = K^{-1} Σ_k h_{k,i}`:
`Σ_k margin z^{k,i} k = (K/(K-1)) Σ_k ⟨w_k, h_{k,i} - h̄_i⟩`.
(The bias cancels: `Σ_k (b_k - (K-1)^{-1} Σ_{j≠k} b_j) = 0`. For the inner products:
`Σ_k Σ_{j≠k} ⟨w_j, h_{k,i}⟩ = Σ_j ⟨w_j, K h̄_i - h_{j,i}⟩`.)

## Lemma C (Young identity; file LayerPeeled)

For `c > 0`:
`Σ_{k,i} ⟨w_k, h_{k,i} - h̄_i⟩ = (c n/2) Σ_k ‖w_k‖² + (1/(2c)) Σ_{k,i} ‖h_{k,i}‖² - (K/(2c)) Σ_i ‖h̄_i‖² - (1/(2c)) Σ_{k,i} ‖h_{k,i} - h̄_i - c w_k‖²`.
(Uses `⟨w,x⟩ = (c/2)‖w‖² + (1/(2c))‖x‖² - (1/(2c))‖x - c w‖²` and `Σ_k ‖h_{k,i} - h̄_i‖² = Σ_k ‖h_{k,i}‖² - K‖h̄_i‖²`.)

Consequence C' (any `E_W, E_H ≥ 0`, feasible): `Σ_{k,i} ⟨w_k, h_{k,i} - h̄_i⟩ ≤ K n √(E_W E_H)`.
For `E_W, E_H > 0` take `c = √(E_H/E_W)`: the first two terms are at most `(c n/2) K E_W + (1/(2c)) K n E_H = K n √(E_W E_H)`.
If `E_W = 0` then all `w_k = 0`; if `E_H = 0` then all `h_{k,i} = 0`; the sum is `0` in both cases.
(Alternatively one Cauchy–Schwarz argument for all cases.)

## Theorem D (lower bound; `minRisk_le_risk`)

Feasible, `E_W, E_H ≥ 0`, any bias: `risk W H b ≥ minRisk K E_W E_H`.
Proof. Lemma A with `t = s0` for every `(k,i)`, average:
`risk ≥ ceFloor K s0 - ceSlope K s0 · (mean margin - s0)`, and by B and C'
`mean margin = (K n)^{-1} (K/(K-1)) Σ_{k,i} ⟨w_k, h_{k,i} - h̄_i⟩ ≤ s0`. Since `ceSlope > 0` the bound follows.

## Theorem E (equality case)

E1 (`logits_sub_eq_of_risk_eq`, any `E_W, E_H ≥ 0`): feasible and `risk = minRisk` imply `z^{k,i}_k - z^{k,i}_j = s0` for all `k, i, j ≠ k`.
Proof. The sum of the `K n` non-negative slacks of Lemma A plus `ceSlope·(s0 - mean margin) ≥ 0` is zero, so every slack is zero; use the equality case of A. Also `mean margin = s0`.

E2 (`isCollapsed_of_risk_eq`, `E_W, E_H > 0`): additionally, with `c = √(E_H/E_W)`:
(i) `Σ_k ‖w_k‖² = K E_W`; (ii) `h̄_i = 0` for all `i`; (iii) `h_{k,i} = c w_k` for all `k,i`
(from equality in C with `mean margin = s0`: every dropped term vanishes).
Then, from E1 and (iii): `c‖w_k‖² - c⟨w_j, w_k⟩ + b_k - b_j = s0` for `j ≠ k`  (∗).
From (ii),(iii): `Σ_k w_k = 0`. Summing (∗) over `j ≠ k`: `K c ‖w_k‖² + K b_k - Σ_j b_j = (K-1) s0`, so `c‖w_k‖² + b_k` does not depend on `k`  (∗∗).
(∗) for `(j,k)` minus (∗) for `(k,j)`: `c(‖w_k‖² - ‖w_j‖²) + 2(b_k - b_j) = 0`; with (∗∗): `b_k = b_j`, hence `‖w_k‖ = ‖w_j‖`,
and by (i) `‖w_k‖² = E_W`. Then (∗) gives `⟨w_j, w_k⟩ = E_W - s0/c = -E_W/(K-1)`.
So `M_k = (√E_W)^{-1} w_k` is a simplex ETF, `w_k = √E_W M_k`, `h_{k,i} = c w_k = √E_H M_k`, and `b` is constant.

E3 (`bias_const_of_risk_eq`, `E_W E_H = 0` allowed): if `E_W = 0` then `W = 0`, if `E_H = 0` then `H = 0`; in both cases E1 reads `b_k - b_j = s0 = 0`.

## Theorem F (attainment; `IsCollapsed.feasible`, `IsCollapsed.risk_eq`)

If `M` is a simplex ETF, `w_k = √E_W M_k`, `h_{k,i} = √E_H M_k`, bias constant `c`: both constraints hold with equality and
`z_k - z_j = √(E_W E_H)(1 + 1/(K-1)) = s0`, so each `ce = ceFloor K s0` and `risk = minRisk`.

## Theorem G (simplex ETF; file SimplexETF)

- Sum zero: `‖Σ M_k‖² = K + K(K-1)(-1/(K-1)) = 0`.
- Gram characterisation: immediate from the definition (`K/(K-1)·(1 - 1/K) = 1`, `K/(K-1)·(-1/K) = -1/(K-1)`).
- From orthonormal `P`: `M_k = √(K/(K-1)) (P_k - K^{-1} Σ_j P_j)` is a simplex ETF (direct computation).
- Converse when `K ≤ dim E`: the span of `M` has dimension `< K ≤ dim E` (the `M_k` sum to zero, so they are linearly dependent),
  so there is a unit `q` orthogonal to all `M_k`; `P_k = √((K-1)/K) M_k + K^{-1/2} q` is orthonormal and reproduces `M`.
- Existence when `K ≤ dim E + 1`: in `EuclideanSpace ℝ ι` the vectors `√(K/(K-1)) (e_k - K^{-1} 𝟙)` form a simplex ETF and lie in the
  hyperplane `𝟙^⊥` of dimension `K - 1`; map that hyperplane isometrically into `E` (`LinearMap.isometryOfOrthonormal`,
  `stdOrthonormalBasis`), or build it from `K - 1` orthonormal vectors of `E` directly.
- Necessity `K ≤ dim E + 1`: any `K - 1` of the vectors are linearly independent (their Gram matrix `K/(K-1)(I - J/K)` restricted to
  `K - 1` indices is positive definite: `xᵀGx = K/(K-1)(Σ x_k² - (Σ x_k)²/K) > 0` for `x ≠ 0` supported on `K-1` indices, by Cauchy–Schwarz).
- Tight frame on the span: for `x = Σ c_l M_l`, `⟨x, M_k⟩ = (K/(K-1))(c_k - c̄)`, `Σ_k ⟨x,M_k⟩² = (K/(K-1))² Σ(c_k - c̄)²`, `‖x‖² = (K/(K-1)) Σ (c_k - c̄)²`.

## Theorem 1 of [FHLS] (`isLPMinimizer_iff_isCollapsed`)

Assume a simplex ETF exists in `E`, `E_W, E_H > 0`. (⇐) F and D. (⇒) a minimizer is feasible and by F its risk is at most
`minRisk`, by D at least; then E2 with `b = 0`. NC1–NC3 follow by unfolding (`classMean H k = h_{k,i} = √E_H M_k`).

## Theorem 1 of [LS] (`isLSMinimizer_iff`)

`κ = Unit`, `E_W = E_H = 1`: `lsLoss u v = K · risk v (fun k _ => u k) 0`. Unit vectors are feasible. `s0 = K/(K-1)`.
(⇐) F and D. (⇒) minimality against the pair `(M, M)` and D give `risk = minRisk`; E2 gives `v_k = M_k`, `u_k = M_k`.

## Theorem 3.1 of [Z] (file Regularized), without first-order conditions

`f = risk + (λ_W/2) a + (λ_H/2) h + (λ_b/2)‖b‖²`, where `a = Σ_k ‖w_k‖²`, `h = Σ_{k,i} ‖h_{k,i}‖²`; `λ_W, λ_H > 0`, `λ_b ≥ 0`.
`regValue(a,h) = minRisk K (a/K) (h/(K n)) + (λ_W/2) a + (λ_H/2) h`.

R1 (`regValue_le_regObj`): `(W,H)` is feasible for `E_W = a/K`, `E_H = h/(K n)`; apply D.
R2: for `a', h' ≥ 0` the collapsed configuration `(√(a'/K) M, √(h'/(K n)) M, 0)` has `Σ‖w‖² = a'`, `Σ‖h‖² = h'`, and `f = regValue(a',h')` (by F).
R3 (`regObj_eq`): at a global minimizer, `f ≤ regValue(a,h)` by R2 with `(a',h') = (a,h)`, and `f ≥ regValue(a,h) + (λ_b/2)‖b‖²` by R1.
   Hence `risk = minRisk K (a/K) (h/(K n))`, `λ_b ‖b‖² = 0`, and `regValue(a,h) ≤ regValue(a',h')` for all `a',h' ≥ 0`.
R4 (`balance`): `risk (t W) (t^{-1} H) b = risk W H b` for `t ≠ 0`, so minimality gives
   `λ_W (t² - 1) a + λ_H (t^{-2} - 1) h ≥ 0` for all `t > 0`. If `a = 0 < h` take `t = 2`; if `h = 0 < a` take `t = 1/2`; contradiction.
   If `a, h > 0`, with `u = λ_W a`, `v = λ_H h`, `t² = √(v/u)`: the expression is `-(√u - √v)²`, so `u = v`.
R5 (`neuralCollapse`): if `a > 0` then `h > 0` (R4), apply E2 with `E_W = a/K`, `E_H = h/(K n)`:
   `‖w_k‖² = a/K`, `⟨w_k, w_l⟩ = -a/(K(K-1))`, `h_{k,i} = √(E_H/E_W) w_k = √(h/(n a)) w_k = √(λ_W/(λ_H n)) w_k`, `Σ_k h_{k,i} = 0`, `b` constant.
   If `a = 0` then `h = 0` (R4), `W = 0`, `H = 0`, and `b` is constant by E3. In both cases `λ_b Σ b_k² = 0` gives `b = 0` or `λ_b = 0`.
R6 (`exists_isRegMinimizer`): `regValue` is continuous on `[0,∞)²`, `regValue ≥ (λ_W/2) a + (λ_H/2) h` (as `minRisk ≥ 0`) and `regValue(0,0) = log K`,
   so its minimum over the quadrant is attained in the compact box `[0, 2 log K/λ_W] × [0, 2 log K/λ_H]` (`IsCompact.exists_isMinOn`).
   The collapsed configuration at the minimizing `(a*, h*)` with zero bias is a global minimizer of `f` by R1 and R2.
R7 (`pos_iff`): let `γ = √(λ_W/(n λ_H))`. On the balanced ray `h = λ_W a/λ_H`: `regValue = ceFloor K (a γ/(K-1)) + λ_W a`.
   (⇐) If `K² n λ_W λ_H < 1`, i.e. `λ_W < γ/K`: with `x = aγ/(K-1)`, `log(1+(K-1)e^{-x}) ≤ log K + ((K-1)/K)(e^{-x} - 1)` (`log y ≤ log y₀ + (y-y₀)/y₀`)
       and `e^{-x} ≤ 1 - x + x²/2` for `x ≥ 0`, so `regValue - log K ≤ a (λ_W - γ/K + a γ²/(2K(K-1))) < 0` for small `a > 0`;
       hence `regValue(0,0) = log K` is not the minimum, so `a ≠ 0` at a minimizer (R3).
   (⇒) If `K² n λ_W λ_H ≥ 1` and `a > 0`: strict tangent bound at `t = 0` (Lemma A applied to `z = (x,0,…,0)`, `x = aγ/(K-1) > 0`):
       `ceFloor K x > log K - ((K-1)/K) x`, so `regValue(a,h) > log K + a(λ_W - γ/K) ≥ log K = regValue(0,0)`, contradicting R3.

