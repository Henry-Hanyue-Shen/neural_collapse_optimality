import NeuralCollapse.LayerPeeled

/-!
# Lu–Steinerberger: neural collapse with cross-entropy loss on the unit sphere

Lu and Steinerberger, *Neural collapse with cross-entropy loss* (arXiv:2012.08465), Theorem 1:
for `n` classes with one feature `u i` and one classifier `v i` per class, all of unit norm in
`ℝ^d` with `d ≥ n - 1`, the global minimum of

  `L(u, v) = ∑ᵢ log ((∑ⱼ exp ⟪v j, u i⟫) / exp ⟪v i, u i⟫)`

is attained exactly when `u` is a simplex ETF and `v = u`.

This is obtained here as a corollary of the layer-peeled lower bound and its equality case
(`NeuralCollapse.minRisk_le_risk`, `NeuralCollapse.isCollapsed_of_risk_eq`) with one example per
class and `E_W = E_H = 1`.
-/

open scoped InnerProductSpace

namespace NeuralCollapse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Lu–Steinerberger cross-entropy objective
`L(u, v) = ∑ᵢ log ((∑ⱼ exp ⟪v j, u i⟫) / exp ⟪v i, u i⟫)`. -/
noncomputable def lsLoss (u v : ι → E) : ℝ :=
  ∑ i, Real.log ((∑ j, Real.exp ⟪v j, u i⟫_ℝ) / Real.exp ⟪v i, u i⟫_ℝ)

/-- `(u, v)` is a global minimizer of the Lu–Steinerberger objective over unit vectors. -/
def IsLSMinimizer (u v : ι → E) : Prop :=
  ((∀ i, ‖u i‖ = 1) ∧ ∀ i, ‖v i‖ = 1) ∧
    ∀ u' v' : ι → E, (∀ i, ‖u' i‖ = 1) → (∀ i, ‖v' i‖ = 1) → lsLoss u v ≤ lsLoss u' v'

/-- The Lu–Steinerberger objective is `n` times the layer-peeled risk with one example per
class and no bias. -/
theorem lsLoss_eq_card_mul_risk (u v : ι → E) :
    lsLoss u v = (Fintype.card ι : ℝ) * risk v (fun k (_ : Unit) => u k) 0 := by
  sorry

/-- Lower bound for the Lu–Steinerberger objective on unit vectors:
`L(u, v) ≥ n log (1 + (n-1) exp (-n/(n-1)))`. -/
theorem lsLoss_ge (hK : 2 ≤ Fintype.card ι) {u v : ι → E} (hu : ∀ i, ‖u i‖ = 1)
    (hv : ∀ i, ‖v i‖ = 1) :
    (Fintype.card ι : ℝ) *
        Real.log (1 + ((Fintype.card ι : ℝ) - 1) *
          Real.exp (-((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)))) ≤ lsLoss u v := by
  sorry

/-- **Lu–Steinerberger, Theorem 1.** Provided a simplex ETF of `n ≥ 2` vectors exists in `E`
(that is, `n ≤ dim E + 1`), a pair `(u, v)` of families of unit vectors is a global minimizer of
the cross-entropy objective if and only if `u` is a simplex ETF and `v = u`. -/
theorem isLSMinimizer_iff (hK : 2 ≤ Fintype.card ι) (hETF : ∃ M : ι → E, IsSimplexETF M)
    (u v : ι → E) : IsLSMinimizer u v ↔ IsSimplexETF u ∧ v = u := by
  sorry

/-- The minimal value of the Lu–Steinerberger objective. -/
theorem IsLSMinimizer.lsLoss_eq {u v : ι → E} (h : IsLSMinimizer u v)
    (hK : 2 ≤ Fintype.card ι) (hETF : ∃ M : ι → E, IsSimplexETF M) :
    lsLoss u v =
      (Fintype.card ι : ℝ) *
        Real.log (1 + ((Fintype.card ι : ℝ) - 1) *
          Real.exp (-((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)))) := by
  sorry

end NeuralCollapse
