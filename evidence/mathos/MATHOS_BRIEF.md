# Independent check requested: two corrections to published neural-collapse proofs

You are asked to act as an independent, adversarial referee. We formalized three published theorems on neural collapse in Lean 4 and, on
the way, concluded that two published texts contain errors. Please check our conclusions from scratch. Try to refute them. Everything you
need is stated below; do not rely on our reasoning where you can derive the fact yourself. Hand derivations only; use a numerical example
only to exhibit a counterexample.

Notation: `K ≥ 2` classes, `n ≥ 1` examples per class, `N = K n`. Features `h_{k,i} ∈ R^p`, classifier rows `w_k ∈ R^p`, bias `b ∈ R^K`.
Cross-entropy of a logit vector `z ∈ R^K` with label `k`: `CE(z,k) = -log( exp(z_k) / Σ_j exp(z_j) )`. A simplex ETF is a family
`m_1..m_K` of unit vectors with `<m_k, m_l> = -1/(K-1)` for `k ≠ l` (it exists in `R^p` iff `p ≥ K-1`).

---------------------------------------------------------------------------------------------------------------------------------------

## Part A. Fang, He, Long, Su, "Exploring deep neural networks via layer-peeled model", PNAS 2021, SI Appendix, proof of Theorem 1

Problem (balanced Layer-Peeled Model):

    minimise   (1/N) Σ_k Σ_i CE(W h_{k,i}, k)        where (W h)_j = <w_j, h>
    subject to (1/K) Σ_k ||w_k||² ≤ E_W   and   (1/K) Σ_k (1/n) Σ_i ||h_{k,i}||² ≤ E_H .

Theorem 1 (as published): for `p ≥ K-1`, every global minimizer satisfies `h_{k,i} = sqrt(E_H/E_W) w_k = sqrt(E_H) m_k` with `(m_k)` a
simplex ETF.

The published proof (SI Appendix, pages 2–3; identical in arXiv:2101.12699 v1–v3), in our transcription. Write `x_j > 0` for the
exponentiated logits `exp(z_j)`.

1. For any constants `C_a, C_b > 0` put `C_c = C_b / ((C_a + C_b)(K-1))`. Since `C_a/(C_a+C_b) + (K-1) C_c = 1`, Jensen for `log` gives

       log( Σ_j x_j ) = log( (C_a/(C_a+C_b)) · ((C_a+C_b) x_k / C_a) + C_c Σ_{j≠k} x_j / C_c )
                      ≥ (C_a/(C_a+C_b)) log( (C_a+C_b) x_k / C_a ) + C_c Σ_{j≠k} log( x_j / C_c ),

   hence   `CE ≥ -(C_b/(C_a+C_b)) [ log x_k - (1/(K-1)) Σ_{j≠k} log x_j ] + C_d`,
   with    `C_d = (C_a/(C_a+C_b)) log((C_a+C_b)/C_a) + (C_b/(C_a+C_b)) log(1/C_c)`.
2. The proof then says: "we set `C_a := exp( sqrt(E_H E_W) )` and `C_b := exp( - sqrt(E_H E_W)/(K-1) )`, which shall lead to the tightest
   lower bound".
3. Summing over the examples and using `2ab ≤ a² + b²` with the two constraints it obtains

       (1/N) Σ_k Σ_i CE(W h_{k,i}, k)  ≥  - (C_b/(C_a+C_b)) · K sqrt(E_H E_W)/(K-1) + C_d  =:  L_0 .

4. Equality discussion: Jensen is an equality only if `(C_a+C_b) x_k / C_a = x_j / C_c` for all `j ≠ k`, i.e. (as the paper writes)
   `<h_{k,i}, w_k> = <h_{k,i}, w_j> + log( C_a (K-1) / C_b )`. The other steps are equalities iff `h_{k,i} - h̄_i = sqrt(E_H/E_W) w_k`,
   both constraints are tight and `h̄_i := (1/K) Σ_k h_{k,i} = 0`.
5. The proof concludes: "Reversely, it is easy to verify that [the bound] reduces to equality when (H, W) admits [the form of the
   theorem]. So `L_0` is the global minimum … and [that form] is the unique form for the minimizers."

Our claims. Put `s = sqrt(E_H E_W)` and `T = K s/(K-1)`.

- **A1.** At the configuration of the theorem (`w_k = sqrt(E_W) m_k`, `h_{k,i} = sqrt(E_H) m_k`) the logit gap is
  `<h,w_k> - <h,w_j> = T` for every `j ≠ k`, and the objective equals `log(1 + (K-1) e^{-T})`.
- **A2.** With the constants of step 2, `log( C_a (K-1)/C_b ) = T + log(K-1)`. So for `K ≥ 3` the equality condition of step 4 does not
  hold at the configuration of the theorem; step 5 is false as printed.
- **A3.** With the constants of step 2, `L_0 = log(1 + e^{-T}) + q · log(K-1)` where `q = e^{-T}/(1 + e^{-T})`. This is a valid lower
  bound, and `L_0 < log(1 + (K-1) e^{-T})` strictly for `K ≥ 3`, with equality for `K = 2`.
- **A4.** For `K ≥ 3` no feasible point attains `L_0` (the set of points satisfying all equality conditions of step 4 is empty), so the
  printed proof does not establish the theorem for `K ≥ 3`.
- **A5.** Repair: with `C_b := (K-1) exp( - s/(K-1) )` (and `C_a` unchanged) the same proof gives `L_0 = log(1 + (K-1) e^{-T})`, the
  equality condition becomes "logit gap = T", and the argument is then correct. Equivalently, the Jensen weights must be the softmax
  probabilities at the collapsed configuration: `1/(1+(K-1)e^{-T})` for the label and `e^{-T}/(1+(K-1)e^{-T})` for each other class.
- **A6.** The theorem itself is true: the minimum is `log(1 + (K-1) e^{-T})` and the minimizers are exactly the configurations of the
  theorem. (Our Lean proof: tangent bound `CE(z,k) ≥ log(1+(K-1)e^{-t}) - β(t)·(margin - t)` with
  `margin = z_k - (1/(K-1)) Σ_{j≠k} z_j`, `β(t) = (K-1)e^{-t}/(1+(K-1)e^{-t})`, equality iff `z_k - z_j = t` for all `j ≠ k`; then the same
  quadratic step.)

Please: verify or refute each of A1–A6 with your own derivation; say whether any reading of the published text (for instance a different
meaning of `C_c`, or of `z`) makes the proof correct as printed; and give your own complete proof of A6, including the equality case.

---------------------------------------------------------------------------------------------------------------------------------------

## Part B. Zhu, Ding, Zhou, Li, You, Sulam, Qu, "A Geometric Analysis of Neural Collapse with Unconstrained Features", NeurIPS 2021, Theorem 3.1

Objective, with `λ_W, λ_H, λ_b > 0`:

    f(W,H,b) = (1/N) Σ_k Σ_i CE(W h_{k,i} + b, k) + (λ_W/2) ||W||_F² + (λ_H/2) ||H||_F² + (λ_b/2) ||b||² .

Theorem 3.1 (NeurIPS proceedings version): assume `d ≥ K-1` and balanced classes. Then any global minimizer satisfies
`||w_1|| = … = ||w_K|| =: w*`, `b = b* 1`, `h_{k,i} = sqrt(λ_W/(λ_H n)) w_k`, `Σ_k h_{k,i} = 0`, where either `b* = 0` or `λ_b = 0`, and the
normalised matrix `M := (1/w*) Wᵀ` satisfies `MᵀM = K/(K-1) (I_K - (1/K) 1 1ᵀ)`. There is no condition on the size of `λ_W, λ_H`.
The end of the published proof studies `ξ(ρ) = log(1 + (K-1) exp(-(ρ/(K-1)) sqrt(λ_W/(λ_H n)))) + λ_W ρ` for `ρ = ||W||_F²` and says only
that `ξ → log K` as `ρ → 0`, `ξ → ∞` as `ρ → ∞`, hence `ξ` "achieves its minimum at a finite ρ".

Our claims (machine-checked in Lean for `d ≥ K-1`, `λ_W, λ_H > 0`, `λ_b ≥ 0`):

- **B1.** A global minimizer of `f` exists.
- **B2.** Every global minimizer satisfies, with `ρ = ||W||_F²`: `||w_k||² = ρ/K`, `<w_k,w_l> = -ρ/(K(K-1))` for `k ≠ l`,
  `h_{k,i} = sqrt(λ_W/(λ_H n)) w_k`, `Σ_k h_{k,i} = 0`, `b` constant, and `b = 0` or `λ_b = 0`.
- **B3.** `ρ > 0` at a global minimizer if and only if `K² n λ_W λ_H < 1`. If `K² n λ_W λ_H ≥ 1`, every global minimizer has `W = 0` and
  `H = 0`, the minimal value is `log K`, and the normalised matrix `M` of Theorem 3.1 is undefined. So Theorem 3.1 as printed needs the
  hypothesis `K² n λ_W λ_H < 1` for its simplex-ETF clause.
- **B4.** For `K² n λ_W λ_H < 1` the common logit gap `g` at the minimizer satisfies `e^{g} = 1/sqrt(n λ_W λ_H) - (K-1)`, i.e. in the
  notation of Hong and Ling (arXiv:2309.09725, Theorem 3.1(c): mean prediction matrix `a (K I - J)` with
  `a = (1/K) log( sqrt(K)/(sqrt(N) λ_Z) - K + 1 )`, `λ_Z = sqrt(λ_W λ_H)`, and `a = 0` iff `N λ_Z ≥ sqrt(N/K)`) one has `g = K a`.
  (B4 is NOT machine-checked; it is our reading of how the two statements fit together.)

Our proof idea for B1–B3, for orientation only: a global minimizer of `f` attains the constrained bound of Part A (which also holds with a
bias, because the bias cancels in the balanced sum of margins) for its own energies `E_W = ρ/K`, `E_H = ||H||_F²/(K n)`, since the
collapsed configuration with the same Frobenius norms and zero bias is a competitor; the balance `λ_W ||W||_F² = λ_H ||H||_F²` follows from
minimality along `(tW, H/t)`; the threshold from the convex scalar function `ξ` on the balanced ray, `ξ'(0) = λ_W - (1/K) sqrt(λ_W/(λ_H n))`.

Please: verify or refute B1–B4 with your own derivation (B3 and B4 matter most); state whether the published proof's last step ("minimum at
a finite ρ") covers the case `ρ = 0`; and say whether you see any way to read Theorem 3.1 that makes it correct for all `λ_W, λ_H > 0`.

---------------------------------------------------------------------------------------------------------------------------------------

## Part C (lower priority). A consequence for a later paper

A 2025 paper applies Theorem 3.1 of Zhu et al. and argues: the size of the optimal `w_k` and `h_{k,i}` is "an increasing function of the
regularization strength, with the limit as λ → ∞ being infinity"; it then fixes `λ_W = λ` and chooses `λ_H` so that the optimal features
have a prescribed norm `sqrt(d)`. Question: for fixed `K, n, λ_W`, describe exactly how `||h_{k,i}||` at the global minimizer depends on
`λ_H ∈ (0, ∞)` (monotonicity, range, limits as `λ_H → 0` and as `λ_H` approaches the threshold `1/(K² n λ_W)`), and decide whether for every
target `c > 0` there is a `λ_H` with `||h_{k,i}|| = c`. This tells us whether that paper's conclusion survives although the stated
monotonicity is wrong.

---------------------------------------------------------------------------------------------------------------------------------------

## Our Lean statements (for a faithfulness reading; you do not need Lean to do Parts A–C)

    theorem fang_he_long_su_theorem_1 {K n p : ℕ} (hK : 2 ≤ K) (hn : 1 ≤ n) (hp : K ≤ p + 1)
        {EW EH : ℝ} (hEW : 0 < EW) (hEH : 0 < EH) (W : Fin K → EuclideanSpace ℝ (Fin p))
        (H : Fin K → Fin n → EuclideanSpace ℝ (Fin p)) :
        lpIsMinimizer EW EH W H ↔
          ∃ M : Fin K → EuclideanSpace ℝ (Fin p), IsSimplexETF M ∧
            (∀ k i, H k i = Real.sqrt EH • M k) ∧ ∀ k i, H k i = Real.sqrt (EH / EW) • W k

    -- minimal value: log (1 + (K - 1) * exp (-(K / (K - 1) * sqrt (EW * EH))))   (theorem fang_he_long_su_exists)

    theorem zhu_et_al_theorem_3_1 … (hK : 2 ≤ K) (hn : 1 ≤ n) (hd : K ≤ d + 1) (hlW : 0 < lW) (hlH : 0 < lH) (hlb : 0 ≤ lb)
        (hmin : ∀ W' H' b', ufmObjective lW lH lb W H b ≤ ufmObjective lW lH lb W' H' b') :
        (∀ k, ‖W k‖ ^ 2 = (∑ l, ‖W l‖ ^ 2) / K) ∧
        (∀ k l, k ≠ l → ⟪W k, W l⟫ = -(∑ m, ‖W m‖ ^ 2) / (K * (K - 1))) ∧
        (∀ k i, H k i = Real.sqrt (lW / (lH * n)) • W k) ∧ (∀ i, ∑ k, H k i = 0) ∧
        ∃ b₀, (∀ k, b k = b₀) ∧ (b₀ = 0 ∨ lb = 0)

    theorem zhu_et_al_nontrivial … (same hypotheses) :
        (0 < ∑ k, ‖W k‖ ^ 2 ↔ (K : ℝ) ^ 2 * n * lW * lH < 1) ∧
        (0 < ∑ k, ‖W k‖ ^ 2 → IsSimplexETF fun k => (1 / Real.sqrt ((∑ l, ‖W l‖ ^ 2) / K)) • W k)

Here `lpIsMinimizer` means: feasible for the two constraints of Part A and minimal among feasible points; `ufmObjective` is `f` of Part B.

## What we would like back

1. A verdict per claim (A1–A6, B1–B4, and Part C): CONFIRMED / REFUTED / UNCLEAR, each with the derivation.
2. For anything refuted or unclear: the exact step, and a counterexample if there is one.
3. Your own proofs of A6 and B3, written so that every equality case is explicit.
4. Anything else in Parts A or B that you find wrong, in the published texts or in our claims.
