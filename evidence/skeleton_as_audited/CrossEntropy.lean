import Mathlib

/-!
# The cross-entropy loss and its tangent lower bound

For a logit vector `z : ι → ℝ` over `K = Fintype.card ι` classes and a label `k`, the cross-entropy
loss is `ce z k = -log (exp (z k) / ∑ⱼ exp (z j))`.

The key inequality (`ceFloor_sub_le_ce`) is the tangent-line bound

  `ce z k ≥ log (1 + (K-1) e^{-t}) - β(t) * (margin z k - t)`,

valid for every real `t`, where `margin z k = z k - (K-1)⁻¹ ∑_{j ≠ k} z j` and
`β(t) = (K-1) e^{-t} / (1 + (K-1) e^{-t})`. Equality holds iff `z k - z j = t` for every `j ≠ k`
(`ce_eq_ceFloor_sub_iff`). This is the weighted Jensen step of Fang–He–Long–Su (SI Appendix, proof
of Theorem 1, with `C_a, C_b` encoding `t`) and the per-example bound in the appendix of Zhu et al.
(arXiv:2105.02375, with `c₁` encoding `t`).
-/

namespace NeuralCollapse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Cross-entropy (softmax) loss of the logit vector `z` against the label `k`:
`-log (exp (z k) / ∑ⱼ exp (z j))`. -/
noncomputable def ce (z : ι → ℝ) (k : ι) : ℝ :=
  -Real.log (Real.exp (z k) / ∑ j, Real.exp (z j))

/-- The margin of the logit vector `z` at label `k`: the label's logit minus the average of the
other `K - 1` logits. -/
noncomputable def margin (z : ι → ℝ) (k : ι) : ℝ :=
  z k - (∑ j ∈ Finset.univ.erase k, z j) / ((Fintype.card ι : ℝ) - 1)

/-- `log (1 + (K-1) e^{-t})`: the cross-entropy of a logit vector over `K` classes whose label
logit exceeds every other logit by exactly `t`. -/
noncomputable def ceFloor (K : ℕ) (t : ℝ) : ℝ :=
  Real.log (1 + ((K : ℝ) - 1) * Real.exp (-t))

/-- `(K-1) e^{-t} / (1 + (K-1) e^{-t})`: minus the derivative of `ceFloor K` at `t`. -/
noncomputable def ceSlope (K : ℕ) (t : ℝ) : ℝ :=
  ((K : ℝ) - 1) * Real.exp (-t) / (1 + ((K : ℝ) - 1) * Real.exp (-t))

theorem ce_eq_log_sum_sub (z : ι → ℝ) (k : ι) :
    ce z k = Real.log (∑ j, Real.exp (z j)) - z k := by
  sorry

theorem ce_eq_log_one_add (z : ι → ℝ) (k : ι) :
    ce z k = Real.log (1 + ∑ j ∈ Finset.univ.erase k, Real.exp (z j - z k)) := by
  sorry

theorem ce_nonneg (z : ι → ℝ) (k : ι) : 0 ≤ ce z k := by
  sorry

/-- Adding the same constant to every logit does not change the loss. -/
theorem ce_add_const (z : ι → ℝ) (c : ℝ) (k : ι) : ce (fun j => z j + c) k = ce z k := by
  sorry

theorem ceFloor_nonneg {K : ℕ} (hK : 1 ≤ K) (t : ℝ) : 0 ≤ ceFloor K t := by
  sorry

theorem ceSlope_pos {K : ℕ} (hK : 2 ≤ K) (t : ℝ) : 0 < ceSlope K t := by
  sorry

theorem ceSlope_lt_one {K : ℕ} (hK : 1 ≤ K) (t : ℝ) : ceSlope K t < 1 := by
  sorry

/-- `ceFloor K` is antitone (for `K ≥ 1`). -/
theorem ceFloor_antitone {K : ℕ} (hK : 1 ≤ K) : Antitone (ceFloor K) := by
  sorry

theorem ceFloor_zero {K : ℕ} : ceFloor K 0 = Real.log K := by
  sorry

/-- If the label logit exceeds every other logit by exactly `t`, the loss is `ceFloor K t`. -/
theorem ce_eq_ceFloor_of_forall_sub_eq {z : ι → ℝ} {k : ι} {t : ℝ}
    (h : ∀ j, j ≠ k → z k - z j = t) : ce z k = ceFloor (Fintype.card ι) t := by
  sorry

/-- **Tangent lower bound for the cross-entropy.** For every reference margin `t`,
`ce z k ≥ ceFloor K t - ceSlope K t * (margin z k - t)`. -/
theorem ceFloor_sub_le_ce (hK : 2 ≤ Fintype.card ι) (z : ι → ℝ) (k : ι) (t : ℝ) :
    ceFloor (Fintype.card ι) t - ceSlope (Fintype.card ι) t * (margin z k - t) ≤ ce z k := by
  sorry

/-- **Equality case of the tangent bound**: equality holds iff the label logit exceeds every
other logit by exactly `t`. -/
theorem ce_eq_ceFloor_sub_iff (hK : 2 ≤ Fintype.card ι) (z : ι → ℝ) (k : ι) (t : ℝ) :
    ce z k = ceFloor (Fintype.card ι) t - ceSlope (Fintype.card ι) t * (margin z k - t) ↔
      ∀ j, j ≠ k → z k - z j = t := by
  sorry

end NeuralCollapse
