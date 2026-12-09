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

omit [DecidableEq ι] in
theorem ce_eq_log_sum_sub (z : ι → ℝ) (k : ι) :
    ce z k = Real.log (∑ j, Real.exp (z j)) - z k := by
  have hs : 0 < ∑ j, Real.exp (z j) :=
    Finset.sum_pos' (fun j _ => (Real.exp_pos (z j)).le)
      ⟨k, Finset.mem_univ k, Real.exp_pos (z k)⟩
  rw [ce, Real.log_div (Real.exp_ne_zero _) hs.ne', Real.log_exp]
  ring

theorem ce_eq_log_one_add (z : ι → ℝ) (k : ι) :
    ce z k = Real.log (1 + ∑ j ∈ Finset.univ.erase k, Real.exp (z j - z k)) := by
  have hs : 0 < ∑ j, Real.exp (z j) :=
    Finset.sum_pos' (fun j _ => (Real.exp_pos (z j)).le)
      ⟨k, Finset.mem_univ k, Real.exp_pos (z k)⟩
  rw [ce_eq_log_sum_sub]
  conv_lhs =>
    rw [← Real.log_exp (z k), ← Real.log_div hs.ne' (Real.exp_ne_zero _),
      Finset.sum_div]
  congr 1
  simpa only [Real.exp_sub, sub_self, Real.exp_zero] using
    (Finset.add_sum_erase Finset.univ (fun j => Real.exp (z j - z k))
      (Finset.mem_univ k)).symm

theorem ce_nonneg (z : ι → ℝ) (k : ι) : 0 ≤ ce z k := by
  rw [ce_eq_log_one_add]
  apply Real.log_nonneg
  have : 0 ≤ ∑ j ∈ Finset.univ.erase k, Real.exp (z j - z k) :=
    Finset.sum_nonneg (fun j _ => (Real.exp_pos _).le)
  linarith

/-- Adding the same constant to every logit does not change the loss. -/
theorem ce_add_const (z : ι → ℝ) (c : ℝ) (k : ι) : ce (fun j => z j + c) k = ce z k := by
  simp only [ce_eq_log_one_add, add_sub_add_right_eq_sub]

theorem ceFloor_nonneg {K : ℕ} (hK : 1 ≤ K) (t : ℝ) : 0 ≤ ceFloor K t := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  apply Real.log_nonneg
  have : 0 ≤ ((K : ℝ) - 1) * Real.exp (-t) := by positivity
  linarith

theorem ceSlope_pos {K : ℕ} (hK : 2 ≤ K) (t : ℝ) : 0 < ceSlope K t := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have : 0 < ((K : ℝ) - 1) * Real.exp (-t) :=
    mul_pos (by linarith) (Real.exp_pos _)
  exact div_pos this (by linarith)

theorem ceSlope_lt_one {K : ℕ} (hK : 1 ≤ K) (t : ℝ) : ceSlope K t < 1 := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hn : 0 ≤ ((K : ℝ) - 1) * Real.exp (-t) := by positivity
  exact (div_lt_one (by linarith)).2 (by linarith)

/-- `ceFloor K` is antitone (for `K ≥ 1`). -/
theorem ceFloor_antitone {K : ℕ} (hK : 1 ≤ K) : Antitone (ceFloor K) := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  intro s t hst
  apply Real.log_le_log
  · have : 0 ≤ ((K : ℝ) - 1) * Real.exp (-t) := by positivity
    linarith
  · gcongr

theorem ceFloor_zero {K : ℕ} : ceFloor K 0 = Real.log K := by
  simp [ceFloor]

/-- If the label logit exceeds every other logit by exactly `t`, the loss is `ceFloor K t`. -/
theorem ce_eq_ceFloor_of_forall_sub_eq {z : ι → ℝ} {k : ι} {t : ℝ}
    (h : ∀ j, j ≠ k → z k - z j = t) : ce z k = ceFloor (Fintype.card ι) t := by
  have hcard : (Fintype.card ι : ℝ) - 1 = ((Finset.univ.erase k).card : ℝ) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨k⟩), Nat.cast_one]
  rw [ce_eq_log_one_add, ceFloor, hcard]
  congr 2
  calc
    ∑ j ∈ Finset.univ.erase k, Real.exp (z j - z k) =
        ∑ j ∈ Finset.univ.erase k, Real.exp (-t) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [show z j - z k = -t by linarith [h j (Finset.mem_erase.mp hj).1]]
    _ = _ := by simp

/-- The tangent bound and its equality case come from the same weighted Jensen inequality.
The weights are `1 / D` at `k` and `exp (-t) / D` elsewhere. The points are
`exp (z j) / (D * p j)`, a common positive rescaling of the blueprint's Jensen points. -/
private theorem ce_tangent_bound_and_eq (hK : 2 ≤ Fintype.card ι)
    (z : ι → ℝ) (k : ι) (t : ℝ) :
    (ceFloor (Fintype.card ι) t - ceSlope (Fintype.card ι) t * (margin z k - t) ≤
      ce z k) ∧
    (ce z k = ceFloor (Fintype.card ι) t -
        ceSlope (Fintype.card ι) t * (margin z k - t) ↔
      ∀ j, j ≠ k → z k - z j = t) := by
  let m : ℝ := (Fintype.card ι : ℝ) - 1
  let D : ℝ := 1 + m * Real.exp (-t)
  let p : ι → ℝ := fun j => if j = k then 1 / D else Real.exp (-t) / D
  let x : ι → ℝ := fun j => Real.exp (z j + if j = k then 0 else t)
  have hm : 0 < m := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hK
    dsimp [m]
    linarith
  have hD : 0 < D := by dsimp [D]; positivity
  have hcard : ((Finset.univ.erase k).card : ℝ) = m := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨k⟩), Nat.cast_one]
  have hsplit (f : ι → ℝ) :
      (∑ j, f j) = f k + ∑ j ∈ Finset.univ.erase k, f j :=
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ k)).symm
  have hp : ∀ j ∈ Finset.univ, 0 < p j := by
    intro j _
    dsimp [p]
    split_ifs <;> positivity
  have hpsum : ∑ j, p j = 1 := by
    rw [hsplit p]
    have hs : (∑ j ∈ Finset.univ.erase k, p j) = m * (Real.exp (-t) / D) := by
      calc
        _ = ∑ j ∈ Finset.univ.erase k, Real.exp (-t) / D := by
          apply Finset.sum_congr rfl
          intro j hj
          simp [p, (Finset.mem_erase.mp hj).1]
        _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, hcard]
    rw [hs]
    simp only [p, if_pos rfl]
    dsimp [D]
    field_simp
  have hx : ∀ j ∈ Finset.univ, x j ∈ Set.Ioi (0 : ℝ) := by
    intro j _
    exact Real.exp_pos _
  have hsum : (∑ j, p j * x j) = (∑ j, Real.exp (z j)) / D := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = k
    · simp [p, x, hj, div_eq_mul_inv, mul_comm]
    · simp only [p, x, if_neg hj, Real.exp_add, div_eq_mul_inv]
      have he : Real.exp (-t) * Real.exp t = 1 := by
        rw [← Real.exp_add]
        simp
      calc
        _ = Real.exp (z j) * D⁻¹ * (Real.exp (-t) * Real.exp t) := by ring
        _ = _ := by rw [he, mul_one]
  have hspos : 0 < ∑ j, Real.exp (z j) :=
    Finset.sum_pos' (fun j _ => (Real.exp_pos _).le)
      ⟨k, Finset.mem_univ k, Real.exp_pos _⟩
  have hlogsum : Real.log (∑ j, p j * x j) =
      ce z k + z k - ceFloor (Fintype.card ι) t := by
    rw [hsum, Real.log_div hspos.ne' hD.ne', ce_eq_log_sum_sub]
    dsimp [ceFloor, D, m]
    ring
  have hlogs : (∑ j, p j * Real.log (x j)) =
      z k - ceSlope (Fintype.card ι) t * (margin z k - t) := by
    rw [hsplit]
    have hs : (∑ j ∈ Finset.univ.erase k, p j * Real.log (x j)) =
        (Real.exp (-t) / D) * ((∑ j ∈ Finset.univ.erase k, z j) + m * t) := by
      calc
        _ = ∑ j ∈ Finset.univ.erase k, (Real.exp (-t) / D) * (z j + t) := by
          apply Finset.sum_congr rfl
          intro j hj
          simp [p, x, (Finset.mem_erase.mp hj).1]
        _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          simp only [Finset.sum_const, nsmul_eq_mul, hcard]
    rw [hs]
    simp only [p, x, ite_true, add_zero, Real.log_exp]
    change 1 / D * z k + Real.exp (-t) / D *
      ((∑ j ∈ Finset.univ.erase k, z j) + m * t) =
      z k - (m * Real.exp (-t) / D) *
        (z k - (∑ j ∈ Finset.univ.erase k, z j) / m - t)
    field_simp
    dsimp [D]
    ring
  have hjensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (fun j hj => (hp j hj).le) hpsum hx
  have heq := strictConcaveOn_log_Ioi.map_sum_eq_iff hp hpsum hx
  simp only [smul_eq_mul] at hjensen heq
  rw [hlogsum, hlogs] at hjensen heq
  constructor
  · linarith
  · constructor
    · intro h j hj
      have he : ce z k + z k - ceFloor (Fintype.card ι) t =
          z k - ceSlope (Fintype.card ι) t * (margin z k - t) := by linarith
      have hxjk := ((heq.mp he) j (Finset.mem_univ j)).trans
        ((heq.mp he) k (Finset.mem_univ k)).symm
      simp only [x, if_neg hj, ite_true, add_zero, Real.exp_eq_exp] at hxjk
      linarith
    · intro h
      have hconst : ∀ j, x j = x k := by
        intro j
        by_cases hj : j = k
        · rw [hj]
        · simp only [x, if_neg hj, ite_true, add_zero, Real.exp_eq_exp]
          linarith [h j hj]
      have hmean : (∑ j, p j * x j) = x k := by
        simp only [hconst, ← Finset.sum_mul, hpsum, one_mul]
      have he := heq.mpr (fun j _ => (hconst j).trans hmean.symm)
      linarith

/-- **Tangent lower bound for the cross-entropy.** For every reference margin `t`,
`ce z k ≥ ceFloor K t - ceSlope K t * (margin z k - t)`. -/
theorem ceFloor_sub_le_ce (hK : 2 ≤ Fintype.card ι) (z : ι → ℝ) (k : ι) (t : ℝ) :
    ceFloor (Fintype.card ι) t - ceSlope (Fintype.card ι) t * (margin z k - t) ≤ ce z k := by
  exact (ce_tangent_bound_and_eq hK z k t).1

/-- **Equality case of the tangent bound**: equality holds iff the label logit exceeds every
other logit by exactly `t`. -/
theorem ce_eq_ceFloor_sub_iff (hK : 2 ≤ Fintype.card ι) (z : ι → ℝ) (k : ι) (t : ℝ) :
    ce z k = ceFloor (Fintype.card ι) t - ceSlope (Fintype.card ι) t * (margin z k - t) ↔
      ∀ j, j ≠ k → z k - z j = t := by
  exact (ce_tangent_bound_and_eq hK z k t).2

end NeuralCollapse
