import NeuralCollapse.LayerPeeled

/-!
# Neural collapse for the weight-decay regularised unconstrained features model

Zhu, Ding, Zhou, Li, You, Sulam, Qu, *A Geometric Analysis of Neural Collapse with Unconstrained
Features* (NeurIPS 2021, arXiv:2105.02375), Theorem 3.1 (Global Optimality Conditions): in the
balanced case every global minimizer `(W, H, b)` of

  `f(W, H, b) = (1/(K n)) ∑ₖ ∑ᵢ ce (W (H k i) + b) k
      + (λ_W/2) ‖W‖_F² + (λ_H/2) ‖H‖_F² + (λ_b/2) ‖b‖²`

satisfies: all rows of `W` have the same norm, `H k i = √(λ_W/(λ_H n)) • W k`, the features of
each example index sum to zero over the classes, `b` is constant with `b = 0` or `λ_b = 0`, and
`W Wᵀ = (ρ/(K-1)) (I - (1/K) 𝟙𝟙ᵀ)` with `ρ = ‖W‖_F²`.

The proof here does not use first-order optimality conditions. It reduces to the layer-peeled
model: a global minimizer of `f` attains the layer-peeled lower bound for its own energies
`E_W = ‖W‖_F²/K`, `E_H = ‖H‖_F²/(K n)`, because the neural-collapse configuration with these
energies and zero bias is a competitor with the same regulariser; the balance
`λ_W ‖W‖_F² = λ_H ‖H‖_F²` follows from the rescaling `(t W, H / t)`.
-/

open scoped InnerProductSpace

namespace NeuralCollapse

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The weight-decay regularised objective of Zhu et al.:
`risk W H b + (λ_W/2) ∑ₖ ‖W k‖² + (λ_H/2) ∑ₖ ∑ᵢ ‖H k i‖² + (λ_b/2) ∑ₖ (b k)²`. -/
noncomputable def regObj (lW lH lb : ℝ) (W : ι → E) (H : ι → κ → E) (b : ι → ℝ) : ℝ :=
  risk W H b + lW / 2 * ∑ k, ‖W k‖ ^ 2 + lH / 2 * ∑ k, ∑ i, ‖H k i‖ ^ 2 +
    lb / 2 * ∑ k, b k ^ 2

/-- `(W, H, b)` is a global minimizer of the regularised objective. -/
def IsRegMinimizer (lW lH lb : ℝ) (W : ι → E) (H : ι → κ → E) (b : ι → ℝ) : Prop :=
  ∀ (W' : ι → E) (H' : ι → κ → E) (b' : ι → ℝ),
    regObj lW lH lb W H b ≤ regObj lW lH lb W' H' b'

/-- The value of the regularised objective on neural-collapse configurations with
`‖W‖_F² = a` and `‖H‖_F² = h`:
`log (1 + (K-1) exp (-√(a h / n)/(K-1))) + (λ_W/2) a + (λ_H/2) h`. -/
noncomputable def regValue (K n : ℕ) (lW lH : ℝ) (a h : ℝ) : ℝ :=
  minRisk K (a / K) (h / (K * n)) + lW / 2 * a + lH / 2 * h

variable {lW lH lb : ℝ} {W : ι → E} {H : ι → κ → E} {b : ι → ℝ}

/-- Lower bound: `f(W, H, b) ≥ regValue (‖W‖_F², ‖H‖_F²) + (λ_b/2) ‖b‖²`. -/
theorem regValue_le_regObj (hK : 2 ≤ Fintype.card ι) [Nonempty κ] (lW lH lb : ℝ)
    (W : ι → E) (H : ι → κ → E) (b : ι → ℝ) :
    regValue (Fintype.card ι) (Fintype.card κ) lW lH
        (∑ k, ‖W k‖ ^ 2) (∑ k, ∑ i, ‖H k i‖ ^ 2) + lb / 2 * ∑ k, b k ^ 2 ≤
      regObj lW lH lb W H b := by
  sorry

/-- Balance of a global minimizer: `λ_W ‖W‖_F² = λ_H ‖H‖_F²`. -/
theorem IsRegMinimizer.balance (hmin : IsRegMinimizer lW lH lb W H b) (hlW : 0 < lW)
    (hlH : 0 < lH) :
    lW * ∑ k, ‖W k‖ ^ 2 = lH * ∑ k, ∑ i, ‖H k i‖ ^ 2 := by
  sorry

/-- **Zhu et al., Theorem 3.1 (Global Optimality Conditions).** Provided a simplex ETF of `K`
vectors exists in `E` (that is, `K ≤ dim E + 1`), every global minimizer `(W, H, b)` of the
regularised objective satisfies, with `ρ = ∑ₖ ‖W k‖²`:

1. `‖W k‖² = ρ / K` for every `k` and `⟪W k, W l⟫ = -ρ / (K (K-1))` for `k ≠ l`,
   that is `W Wᵀ = (ρ/(K-1)) (I - (1/K) 𝟙𝟙ᵀ)`;
2. `H k i = √(λ_W / (λ_H n)) • W k` for all `k`, `i`, and `∑ₖ H k i = 0` for every `i`;
3. `b` is constant, and `b = 0` or `λ_b = 0`. -/
theorem IsRegMinimizer.neuralCollapse (hmin : IsRegMinimizer lW lH lb W H b)
    (hK : 2 ≤ Fintype.card ι) [Nonempty κ] (hlW : 0 < lW) (hlH : 0 < lH) (hlb : 0 ≤ lb)
    (hETF : ∃ M : ι → E, IsSimplexETF M) :
    (∀ k, ‖W k‖ ^ 2 = (∑ l, ‖W l‖ ^ 2) / (Fintype.card ι : ℝ)) ∧
      (∀ k l, k ≠ l →
        ⟪W k, W l⟫_ℝ =
          -(∑ m, ‖W m‖ ^ 2) / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))) ∧
      (∀ k i, H k i = Real.sqrt (lW / (lH * (Fintype.card κ : ℝ))) • W k) ∧
      (∀ i, ∑ k, H k i = 0) ∧
      ∃ b₀ : ℝ, (∀ k, b k = b₀) ∧ (b₀ = 0 ∨ lb = 0) := by
  sorry

/-- Gram-matrix form of item 1 of `IsRegMinimizer.neuralCollapse`:
`W Wᵀ = (ρ/(K-1)) (I - (1/K) 𝟙𝟙ᵀ)` with `ρ = ∑ₖ ‖W k‖²`. -/
theorem IsRegMinimizer.gram_eq (hmin : IsRegMinimizer lW lH lb W H b)
    (hK : 2 ≤ Fintype.card ι) [Nonempty κ] (hlW : 0 < lW) (hlH : 0 < lH) (hlb : 0 ≤ lb)
    (hETF : ∃ M : ι → E, IsSimplexETF M) :
    Matrix.gram ℝ W =
      ((∑ k, ‖W k‖ ^ 2) / ((Fintype.card ι : ℝ) - 1)) •
        ((1 : Matrix ι ι ℝ) - (1 / (Fintype.card ι : ℝ)) • Matrix.of fun _ _ => (1 : ℝ)) := by
  sorry

/-- At a global minimizer with `W ≠ 0`, the normalised classifier rows form a simplex ETF. -/
theorem IsRegMinimizer.isSimplexETF (hmin : IsRegMinimizer lW lH lb W H b)
    (hK : 2 ≤ Fintype.card ι) [Nonempty κ] (hlW : 0 < lW) (hlH : 0 < lH) (hlb : 0 ≤ lb)
    (hETF : ∃ M : ι → E, IsSimplexETF M) (hW : 0 < ∑ k, ‖W k‖ ^ 2) :
    IsSimplexETF fun k =>
      (Real.sqrt ((∑ l, ‖W l‖ ^ 2) / (Fintype.card ι : ℝ)))⁻¹ • W k := by
  sorry

/-- The value of the regularised objective at a global minimizer is the minimum of `regValue`
over the quadrant `a, h ≥ 0`. -/
theorem IsRegMinimizer.regObj_eq (hmin : IsRegMinimizer lW lH lb W H b)
    (hK : 2 ≤ Fintype.card ι) [Nonempty κ] (hlb : 0 ≤ lb)
    (hETF : ∃ M : ι → E, IsSimplexETF M) :
    regObj lW lH lb W H b =
        regValue (Fintype.card ι) (Fintype.card κ) lW lH
          (∑ k, ‖W k‖ ^ 2) (∑ k, ∑ i, ‖H k i‖ ^ 2) ∧
      ∀ a h : ℝ, 0 ≤ a → 0 ≤ h →
        regValue (Fintype.card ι) (Fintype.card κ) lW lH
            (∑ k, ‖W k‖ ^ 2) (∑ k, ∑ i, ‖H k i‖ ^ 2) ≤
          regValue (Fintype.card ι) (Fintype.card κ) lW lH a h := by
  sorry

/-- **Non-vacuity.** The regularised objective has a global minimizer (for `λ_W, λ_H > 0`,
`λ_b ≥ 0`), provided a simplex ETF of `K` vectors exists in `E`. -/
theorem exists_isRegMinimizer (hK : 2 ≤ Fintype.card ι) [Nonempty κ] (hlW : 0 < lW)
    (hlH : 0 < lH) (hlb : 0 ≤ lb) (hETF : ∃ M : ι → E, IsSimplexETF M) :
    ∃ (W : ι → E) (H : ι → κ → E) (b : ι → ℝ), IsRegMinimizer lW lH lb W H b := by
  sorry

/-- **Sharp threshold for non-trivial collapse.** A global minimizer has `W ≠ 0` if and only if
`K² n λ_W λ_H < 1`; otherwise `W = 0` and `H = 0`. -/
theorem IsRegMinimizer.pos_iff (hmin : IsRegMinimizer lW lH lb W H b)
    (hK : 2 ≤ Fintype.card ι) [Nonempty κ] (hlW : 0 < lW) (hlH : 0 < lH) (hlb : 0 ≤ lb)
    (hETF : ∃ M : ι → E, IsSimplexETF M) :
    0 < ∑ k, ‖W k‖ ^ 2 ↔
      (Fintype.card ι : ℝ) ^ 2 * (Fintype.card κ : ℝ) * lW * lH < 1 := by
  sorry

end NeuralCollapse
