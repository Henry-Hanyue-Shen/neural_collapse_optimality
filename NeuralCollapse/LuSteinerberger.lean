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

omit [DecidableEq ι] in
/-- The Lu–Steinerberger objective is `n` times the layer-peeled risk with one example per
class and no bias. -/
theorem lsLoss_eq_card_mul_risk (u v : ι → E) :
    lsLoss u v = (Fintype.card ι : ℝ) * risk v (fun k (_ : Unit) => u k) 0 := by
  by_cases hcard : Fintype.card ι = 0
  · letI : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    simp [lsLoss, risk]
  · have hcard' : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
    simp only [risk, Fintype.card_unique, Nat.cast_one, mul_one, Finset.univ_unique,
      Finset.sum_singleton,
      mul_div_cancel₀ _ hcard']
    unfold lsLoss
    apply Finset.sum_congr rfl
    intro i _
    simp only [ce, logits, Pi.zero_apply, add_zero]
    rw [← Real.log_inv, inv_div]

omit [DecidableEq ι] [InnerProductSpace ℝ E] in
private lemma ls_feasible_of_unit (hK : 2 ≤ Fintype.card ι) {u v : ι → E}
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1) :
    Feasible 1 1 v (fun k (_ : Unit) => u k) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast (show Fintype.card ι ≠ 0 by omega)
  simp [Feasible, hu, hv, hcard]

/-- Lower bound for the Lu–Steinerberger objective on unit vectors:
`L(u, v) ≥ n log (1 + (n-1) exp (-n/(n-1)))`. -/
theorem lsLoss_ge (hK : 2 ≤ Fintype.card ι) {u v : ι → E} (hu : ∀ i, ‖u i‖ = 1)
    (hv : ∀ i, ‖v i‖ = 1) :
    (Fintype.card ι : ℝ) *
        Real.log (1 + ((Fintype.card ι : ℝ) - 1) *
          Real.exp (-((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)))) ≤ lsLoss u v := by
  rw [lsLoss_eq_card_mul_risk]
  have hrisk := minRisk_le_risk hK (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 1) (ls_feasible_of_unit hK hu hv) 0
  simpa [minRisk, ceFloor] using
    mul_le_mul_of_nonneg_left hrisk (Nat.cast_nonneg (Fintype.card ι))

private lemma ls_risk_eq_of_simplexETF (hK : 2 ≤ Fintype.card ι) {M : ι → E}
    (hM : IsSimplexETF M) :
    risk M (fun k (_ : Unit) => M k) 0 = minRisk (Fintype.card ι) 1 1 := by
  have hc : IsCollapsed 1 1 M (fun k (_ : Unit) => M k) :=
    ⟨M, hM, by simp, by simp⟩
  exact hc.risk_eq hK zero_le_one 0

/-- **Lu–Steinerberger, Theorem 1.** Provided a simplex ETF of `n ≥ 2` vectors exists in `E`
(that is, `n ≤ dim E + 1`), a pair `(u, v)` of families of unit vectors is a global minimizer of
the cross-entropy objective if and only if `u` is a simplex ETF and `v = u`. (The paper says the
global minimum "corresponds to" this case, which is read as `↔` as in its proof; `n ≥ 2` is
implicit there.) -/
theorem isLSMinimizer_iff (hK : 2 ≤ Fintype.card ι) (hETF : ∃ M : ι → E, IsSimplexETF M)
    (u v : ι → E) : IsLSMinimizer u v ↔ IsSimplexETF u ∧ v = u := by
  have hcard : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast (show 0 < Fintype.card ι by omega)
  constructor
  · intro h
    obtain ⟨M, hM⟩ := hETF
    have hMval := ls_risk_eq_of_simplexETF hK hM
    have hupper := h.2 M M hM.1 hM.1
    rw [lsLoss_eq_card_mul_risk, lsLoss_eq_card_mul_risk, hMval] at hupper
    have hF := ls_feasible_of_unit hK h.1.1 h.1.2
    have heq : risk v (fun k (_ : Unit) => u k) 0 = minRisk (Fintype.card ι) 1 1 :=
      le_antisymm (le_of_mul_le_mul_left hupper hcard)
        (minRisk_le_risk hK zero_le_one zero_le_one hF 0)
    obtain ⟨⟨M', hM', hv', hu'⟩, _⟩ :=
      isCollapsed_of_risk_eq hK zero_lt_one zero_lt_one hF heq
    have huM : u = M' := funext fun k => by simpa using hu' k ()
    have hvM : v = M' := funext fun k => by simpa using hv' k
    rw [huM, hvM]
    exact ⟨hM', rfl⟩
  · rintro ⟨hu, rfl⟩
    refine ⟨⟨hu.1, hu.1⟩, ?_⟩
    intro u' v' hu' hv'
    rw [lsLoss_eq_card_mul_risk, lsLoss_eq_card_mul_risk,
      ls_risk_eq_of_simplexETF hK hu]
    exact mul_le_mul_of_nonneg_left
      (minRisk_le_risk hK zero_le_one zero_le_one (ls_feasible_of_unit hK hu' hv') 0)
      hcard.le

/-- The minimal value of the Lu–Steinerberger objective. -/
theorem IsLSMinimizer.lsLoss_eq {u v : ι → E} (h : IsLSMinimizer u v)
    (hK : 2 ≤ Fintype.card ι) (hETF : ∃ M : ι → E, IsSimplexETF M) :
    lsLoss u v =
      (Fintype.card ι : ℝ) *
        Real.log (1 + ((Fintype.card ι : ℝ) - 1) *
          Real.exp (-((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)))) := by
  obtain ⟨hu, rfl⟩ := (isLSMinimizer_iff hK hETF u v).mp h
  rw [lsLoss_eq_card_mul_risk, ls_risk_eq_of_simplexETF hK hu]
  simp [minRisk, ceFloor]

end NeuralCollapse
