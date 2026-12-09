import NeuralCollapse.SimplexETF
import NeuralCollapse.CrossEntropy

/-!
# Neural collapse in the layer-peeled (unconstrained features) model with cross-entropy loss

Setting (Fang, He, Long, Su, *Exploring deep neural networks via layer-peeled model: Minority
collapse in imbalanced training*, PNAS 2021, arXiv:2101.12699, balanced case):
`K = Fintype.card ι` classes, `n = Fintype.card κ` training examples per class, last-layer
classifiers `W k : E`, last-layer features `H k i : E` (free optimisation variables), and

  minimise `(1/(K n)) ∑ₖ ∑ᵢ ce (W · H k i) k`
  subject to `(1/K) ∑ₖ ‖W k‖² ≤ E_W` and `(1/K) ∑ₖ (1/n) ∑ᵢ ‖H k i‖² ≤ E_H`.

Main statements

* `minRisk_le_risk`: every feasible point has risk at least
  `minRisk K E_W E_H = log (1 + (K-1) exp (-(K/(K-1)) √(E_W E_H)))` (with or without a bias).
* `IsCollapsed.risk_eq`, `IsCollapsed.feasible`: neural-collapse configurations are feasible and
  attain this value.
* `isCollapsed_of_risk_eq`: a feasible point attaining this value is a neural-collapse
  configuration (and its bias, if any, is constant).
* `isLPMinimizer_iff_isCollapsed`: **Theorem 1 of Fang–He–Long–Su**; the global minimizers are
  exactly the configurations `H k i = √E_H • M k`, `W k = √E_W • M k` with `M` a simplex ETF.
* `IsLPMinimizer.nc1`, `.nc2`, `.nc3`: the three neural-collapse properties.
-/

open scoped InnerProductSpace

namespace NeuralCollapse

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Logits of the feature vector `h` under the linear classifier with rows `W` and bias `b`:
`(W h + b) j = ⟪W j, h⟫ + b j`. -/
noncomputable def logits (W : ι → E) (b : ι → ℝ) (h : E) : ι → ℝ :=
  fun j => ⟪W j, h⟫_ℝ + b j

/-- Empirical cross-entropy risk of the balanced unconstrained features model:
`(1/(K n)) ∑ₖ ∑ᵢ ce (W (H k i) + b) k`. -/
noncomputable def risk (W : ι → E) (H : ι → κ → E) (b : ι → ℝ) : ℝ :=
  (∑ k, ∑ i, ce (logits W b (H k i)) k) / ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ))

/-- The two norm constraints of the layer-peeled model:
`(1/K) ∑ₖ ‖W k‖² ≤ E_W` and `(1/K) ∑ₖ (1/n) ∑ᵢ ‖H k i‖² ≤ E_H`. -/
def Feasible (EW EH : ℝ) (W : ι → E) (H : ι → κ → E) : Prop :=
  (∑ k, ‖W k‖ ^ 2) / (Fintype.card ι : ℝ) ≤ EW ∧
    (∑ k, (∑ i, ‖H k i‖ ^ 2) / (Fintype.card κ : ℝ)) / (Fintype.card ι : ℝ) ≤ EH

/-- The optimal value of the layer-peeled model:
`log (1 + (K-1) exp (-(K/(K-1)) √(E_W E_H)))`. -/
noncomputable def minRisk (K : ℕ) (EW EH : ℝ) : ℝ :=
  ceFloor K ((K : ℝ) / ((K : ℝ) - 1) * Real.sqrt (EW * EH))

/-- Neural-collapse configuration with energies `E_W`, `E_H`: there is a simplex ETF `M` with
`W k = √E_W • M k` and `H k i = √E_H • M k` for all `k`, `i`. -/
def IsCollapsed (EW EH : ℝ) (W : ι → E) (H : ι → κ → E) : Prop :=
  ∃ M : ι → E, IsSimplexETF M ∧ (∀ k, W k = Real.sqrt EW • M k) ∧
    ∀ k i, H k i = Real.sqrt EH • M k

/-- `(W, H)` is a global minimizer of the layer-peeled model (no bias) with energies
`E_W`, `E_H`. -/
def IsLPMinimizer (EW EH : ℝ) (W : ι → E) (H : ι → κ → E) : Prop :=
  Feasible EW EH W H ∧
    ∀ (W' : ι → E) (H' : ι → κ → E), Feasible EW EH W' H' → risk W H 0 ≤ risk W' H' 0

/-- `(W, H, b)` is a global minimizer of the layer-peeled model with a free bias `b`. -/
def IsLPMinimizerBias (EW EH : ℝ) (W : ι → E) (H : ι → κ → E) (b : ι → ℝ) : Prop :=
  Feasible EW EH W H ∧
    ∀ (W' : ι → E) (H' : ι → κ → E) (b' : ι → ℝ), Feasible EW EH W' H' →
      risk W H b ≤ risk W' H' b'

/-- The mean of the features of class `k`. -/
noncomputable def classMean (H : ι → κ → E) (k : ι) : E :=
  (Fintype.card κ : ℝ)⁻¹ • ∑ i, H k i

variable {EW EH : ℝ} {W : ι → E} {H : ι → κ → E} {b : ι → ℝ}

omit [DecidableEq ι] in
private lemma lp_card_pos (hK : 2 ≤ Fintype.card ι) : 0 < (Fintype.card ι : ℝ) := by
  exact_mod_cast (by omega : 0 < Fintype.card ι)

omit [DecidableEq ι] [InnerProductSpace ℝ E] in
private lemma lp_feasible_sums (hK : 2 ≤ Fintype.card ι) [Nonempty κ]
    (hF : Feasible EW EH W H) :
    (∑ k, ‖W k‖ ^ 2) ≤ (Fintype.card ι : ℝ) * EW ∧
    (∑ k, ∑ i, ‖H k i‖ ^ 2) ≤ (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * EH := by
  have hn : 0 < (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos
  constructor
  · simpa [mul_comm] using (div_le_iff₀ (lp_card_pos hK)).1 hF.1
  · have hf := hF.2
    rw [← Finset.sum_div] at hf
    have ht := (div_le_iff₀ hn).1 ((div_le_iff₀ (lp_card_pos hK)).1 hf)
    convert ht using 1
    ring

omit [DecidableEq ι] [InnerProductSpace ℝ E] in
private lemma lp_zero_W (hK : 2 ≤ Fintype.card ι) [Nonempty κ]
    (hF : Feasible 0 EH W H) : ∀ k, W k = 0 := by
  have ht := (lp_feasible_sums hK hF).1
  simp only [mul_zero] at ht
  have hz : ∑ k, ‖W k‖ ^ 2 = 0 := le_antisymm ht (Finset.sum_nonneg (fun k _ => sq_nonneg _))
  intro k
  have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ‖W k‖)).1 hz k (Finset.mem_univ k)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk)

omit [DecidableEq ι] [InnerProductSpace ℝ E] in
private lemma lp_zero_H (hK : 2 ≤ Fintype.card ι) [Nonempty κ]
    (hF : Feasible EW 0 W H) : ∀ k i, H k i = 0 := by
  have ht := (lp_feasible_sums hK hF).2
  simp only [mul_zero] at ht
  have hn (k : ι) : 0 ≤ ∑ i, ‖H k i‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hz : ∑ k, ∑ i, ‖H k i‖ ^ 2 = 0 := le_antisymm ht (Finset.sum_nonneg (fun k _ => hn k))
  intro k i
  have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hn k)).1 hz k (Finset.mem_univ k)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖H k i‖)).1 hk i (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)

private noncomputable def lpMean (H : ι → κ → E) (i : κ) : E :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ k, H k i

private noncomputable def lpInteraction (W : ι → E) (H : ι → κ → E) : ℝ :=
  ∑ k, ∑ i, ⟪W k, H k i - lpMean H i⟫_ℝ

private lemma lp_margin_formula (hK : 2 ≤ Fintype.card ι) (z : ι → ℝ) (k : ι) :
    margin z k = ((Fintype.card ι : ℝ) * z k - ∑ j, z j) / ((Fintype.card ι : ℝ) - 1) := by
  have he := Finset.sum_erase_add Finset.univ z (Finset.mem_univ k)
  have hm : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hK
    linarith
  unfold margin
  field_simp
  nlinarith

omit [Fintype κ] in
private lemma lp_sum_margin (hK : 2 ≤ Fintype.card ι) (W : ι → E) (H : ι → κ → E)
    (b : ι → ℝ) (i : κ) :
    ∑ k, margin (logits W b (H k i)) k =
      (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) *
        ∑ k, ⟪W k, H k i - lpMean H i⟫_ℝ := by
  have hK0 := ne_of_gt (lp_card_pos hK)
  simp only [lp_margin_formula hK, logits, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_div, ← Finset.mul_sum, inner_sub_right, lpMean, real_inner_smul_right,
    inner_sum, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun k j => ⟪W j, H k i⟫_ℝ)]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

private lemma lp_sum_margins (hK : 2 ≤ Fintype.card ι) (W : ι → E) (H : ι → κ → E)
    (b : ι → ℝ) :
    ∑ k, ∑ i, margin (logits W b (H k i)) k =
      (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) * lpInteraction W H := by
  rw [Finset.sum_comm]
  simp_rw [lp_sum_margin hK, ← Finset.mul_sum]
  rw [lpInteraction, Finset.sum_comm]

omit [DecidableEq ι] [Fintype κ] in
private lemma lp_centered_energy (hK : 2 ≤ Fintype.card ι) (H : ι → κ → E) (i : κ) :
    ∑ k, ‖H k i - lpMean H i‖ ^ 2 =
      ∑ k, ‖H k i‖ ^ 2 - (Fintype.card ι : ℝ) * ‖lpMean H i‖ ^ 2 := by
  have hsum : ∑ k, H k i = (Fintype.card ι : ℝ) • lpMean H i := by
    simp [lpMean, smul_smul, ne_of_gt (lp_card_pos hK)]
  simp_rw [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← sum_inner, hsum, real_inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

omit [DecidableEq ι] in
private lemma lp_young_identity (hK : 2 ≤ Fintype.card ι) (W : ι → E)
    (H : ι → κ → E) (c : ℝ) :
    2 * c * lpInteraction W H + (Fintype.card ι : ℝ) * (∑ i, ‖lpMean H i‖ ^ 2) +
      (∑ k, ∑ i, ‖H k i - lpMean H i - c • W k‖ ^ 2) =
    c ^ 2 * (Fintype.card κ : ℝ) * (∑ k, ‖W k‖ ^ 2) + ∑ k, ∑ i, ‖H k i‖ ^ 2 := by
  have hp (k : ι) (i : κ) : ‖H k i - lpMean H i - c • W k‖ ^ 2 =
      ‖H k i - lpMean H i‖ ^ 2 - 2 * c * ⟪W k, H k i - lpMean H i⟫_ℝ + c ^ 2 * ‖W k‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (H k i - lpMean H i),
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  simp_rw [hp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have he : ∑ k, ∑ i, ‖H k i - lpMean H i‖ ^ 2 =
      (∑ k, ∑ i, ‖H k i‖ ^ 2) - (Fintype.card ι : ℝ) * ∑ i, ‖lpMean H i‖ ^ 2 := by
    rw [Finset.sum_comm]
    simp_rw [lp_centered_energy hK, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [he]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    lpInteraction]
  ring
private lemma lp_scale_facts (hEW : 0 < EW) (hEH : 0 < EH) :
    0 < Real.sqrt (EH / EW) ∧
    Real.sqrt (EH / EW) ^ 2 * EW = EH ∧
    Real.sqrt (EH / EW) * Real.sqrt (EW * EH) = EH := by
  refine ⟨Real.sqrt_pos.2 (div_pos hEH hEW), ?_, ?_⟩
  · rw [Real.sq_sqrt (div_pos hEH hEW).le, div_mul_cancel₀ _ hEW.ne']
  · rw [Real.sqrt_div hEH.le, Real.sqrt_mul hEW.le]
    field_simp
    nlinarith [Real.sq_sqrt hEH.le]

omit [DecidableEq ι] in
private lemma lp_interaction_le_pos (hK : 2 ≤ Fintype.card ι) [Nonempty κ]
    (hEW : 0 < EW) (hEH : 0 < EH) (hF : Feasible EW EH W H) :
    lpInteraction W H ≤ (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * Real.sqrt (EW * EH) := by
  obtain ⟨hc, hc2, hcs⟩ := lp_scale_facts hEW hEH
  let c := Real.sqrt (EH / EW)
  have hid := lp_young_identity hK W H c
  obtain ⟨hw, hh⟩ := lp_feasible_sums hK hF
  have hn : 0 < (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos
  have hb := mul_le_mul_of_nonneg_left hw (show 0 ≤ c ^ 2 * (Fintype.card κ : ℝ) by positivity)
  have hm : 0 ≤ (Fintype.card ι : ℝ) * ∑ i, ‖lpMean H i‖ ^ 2 := by positivity
  have hr : 0 ≤ ∑ k, ∑ i, ‖H k i - lpMean H i - c • W k‖ ^ 2 := by positivity
  have he : c ^ 2 * (Fintype.card κ : ℝ) * ((Fintype.card ι : ℝ) * EW) +
      (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * EH =
      2 * c * ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * Real.sqrt (EW * EH)) := by
    calc
      _ = (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * (c ^ 2 * EW + EH) := by ring
      _ = (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * (EH + EH) := by rw [hc2]
      _ = (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) *
          (c * Real.sqrt (EW * EH) + c * Real.sqrt (EW * EH)) := by rw [hcs]
      _ = _ := by ring
  nlinarith

omit [DecidableEq ι] in
private lemma lp_interaction_le (hK : 2 ≤ Fintype.card ι) [Nonempty κ]
    (hEW : 0 ≤ EW) (hEH : 0 ≤ EH) (hF : Feasible EW EH W H) :
    lpInteraction W H ≤ (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * Real.sqrt (EW * EH) := by
  rcases hEW.eq_or_lt with he | he
  · subst EW
    simp [lpInteraction, lp_zero_W hK hF]
  rcases hEH.eq_or_lt with hh | hh
  · subst EH
    simp [lpInteraction, lpMean, lp_zero_H hK hF]
  exact lp_interaction_le_pos hK he hh hF

omit [DecidableEq ι] in
private lemma lp_interaction_eq (hK : 2 ≤ Fintype.card ι) [Nonempty κ]
    (hEW : 0 < EW) (hEH : 0 < EH) (hF : Feasible EW EH W H)
    (heq : lpInteraction W H = (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * Real.sqrt (EW * EH)) :
    (∑ k, ‖W k‖ ^ 2) = (Fintype.card ι : ℝ) * EW ∧
    (∀ i, lpMean H i = 0) ∧ ∀ k i, H k i = Real.sqrt (EH / EW) • W k := by
  obtain ⟨hc, hc2, hcs⟩ := lp_scale_facts hEW hEH
  let c := Real.sqrt (EH / EW)
  have hid := lp_young_identity hK W H c
  obtain ⟨hw, hh⟩ := lp_feasible_sums hK hF
  have hn : 0 < (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcn : 0 < c ^ 2 * (Fintype.card κ : ℝ) := mul_pos (sq_pos_of_pos hc) hn
  have hb := mul_le_mul_of_nonneg_left hw hcn.le
  have hm : 0 ≤ (Fintype.card ι : ℝ) * ∑ i, ‖lpMean H i‖ ^ 2 := by positivity
  have hr : 0 ≤ ∑ k, ∑ i, ‖H k i - lpMean H i - c • W k‖ ^ 2 := by positivity
  have he : c ^ 2 * (Fintype.card κ : ℝ) * ((Fintype.card ι : ℝ) * EW) +
      (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * EH =
      2 * c * ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * Real.sqrt (EW * EH)) := by
    calc
      _ = (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * (c ^ 2 * EW + EH) := by ring
      _ = (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * (EH + EH) := by rw [hc2]
      _ = (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) *
          (c * Real.sqrt (EW * EH) + c * Real.sqrt (EW * EH)) := by rw [hcs]
      _ = _ := by ring
  rw [heq] at hid
  have hm0 : (Fintype.card ι : ℝ) * ∑ i, ‖lpMean H i‖ ^ 2 = 0 := by linarith
  have hr0 : ∑ k, ∑ i, ‖H k i - lpMean H i - c • W k‖ ^ 2 = 0 := by linarith
  have hm' : ∀ i, lpMean H i = 0 := by
    have hz := (mul_eq_zero.mp hm0).resolve_left (ne_of_gt (lp_card_pos hK))
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖lpMean H i‖)).1 hz i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  refine ⟨?_, hm', ?_⟩
  · nlinarith
  · intro k i
    have hk := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => Finset.sum_nonneg (fun i _ => sq_nonneg ‖H k i - lpMean H i - c • W k‖))).1 hr0 k (Finset.mem_univ k)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => sq_nonneg ‖H k i - lpMean H i - c • W k‖)).1 hk i (Finset.mem_univ i)
    have hz := norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
    simpa only [hm', sub_zero, sub_eq_zero] using hz

private lemma lp_margin_bound (hK : 2 ≤ Fintype.card ι) [Nonempty κ]
    (hEW : 0 ≤ EW) (hEH : 0 ≤ EH) (hF : Feasible EW EH W H) (b : ι → ℝ) :
    (∑ k, ∑ i, margin (logits W b (H k i)) k) ≤
      ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) *
        ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) * Real.sqrt (EW * EH)) := by
  have hk : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hK
  have hkm : 0 < (Fintype.card ι : ℝ) - 1 := by linarith
  rw [lp_sum_margins hK]
  calc
    _ ≤ ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) *
        ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * Real.sqrt (EW * EH)) :=
      mul_le_mul_of_nonneg_left (lp_interaction_le hK hEW hEH hF) (by positivity)
    _ = _ := by ring

private lemma lp_sum_tangent (W : ι → E) (H : ι → κ → E) (b : ι → ℝ) (t : ℝ) :
    (∑ k, ∑ i, (ceFloor (Fintype.card ι) t -
      ceSlope (Fintype.card ι) t * (margin (logits W b (H k i)) k - t))) =
    ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) * ceFloor (Fintype.card ι) t -
      ceSlope (Fintype.card ι) t * ((∑ k, ∑ i, margin (logits W b (H k i)) k) -
        ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) * t) := by
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

private lemma lp_tangent_sum_le (hK : 2 ≤ Fintype.card ι) (W : ι → E)
    (H : ι → κ → E) (b : ι → ℝ) (t : ℝ) :
    ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) * ceFloor (Fintype.card ι) t -
      ceSlope (Fintype.card ι) t * ((∑ k, ∑ i, margin (logits W b (H k i)) k) -
        ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) * t) ≤
      ∑ k, ∑ i, ce (logits W b (H k i)) k := by
  rw [← lp_sum_tangent]
  exact Finset.sum_le_sum (fun k _ => Finset.sum_le_sum
    (fun i _ => ceFloor_sub_le_ce hK _ k t))

private lemma lp_equality_data (hK : 2 ≤ Fintype.card ι) [Nonempty κ]
    (hEW : 0 ≤ EW) (hEH : 0 ≤ EH) (hF : Feasible EW EH W H)
    (h : risk W H b = minRisk (Fintype.card ι) EW EH) :
    lpInteraction W H = (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * Real.sqrt (EW * EH) ∧
    ∀ k i, ce (logits W b (H k i)) k =
      ceFloor (Fintype.card ι) ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) * Real.sqrt (EW * EH)) -
      ceSlope (Fintype.card ι) ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) * Real.sqrt (EW * EH)) *
        (margin (logits W b (H k i)) k -
          ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) * Real.sqrt (EW * EH))) := by
  let t := (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) * Real.sqrt (EW * EH)
  have hm := lp_margin_bound hK hEW hEH hF b
  have ht := lp_tangent_sum_le hK W H b t
  have hs := ceSlope_pos hK t
  have hn : 0 < (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos
  have he : (∑ k, ∑ i, ce (logits W b (H k i)) k) =
      ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) * ceFloor (Fintype.card ι) t := by
    have hh := (div_eq_iff (ne_of_gt (mul_pos (lp_card_pos hK) hn))).1 h
    simpa only [minRisk, mul_comm] using hh
  have hmargin : (∑ k, ∑ i, margin (logits W b (H k i)) k) =
      ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) * t := by
    rw [he] at ht
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [lp_sum_margins hK] at hmargin
    have hk : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hK
    have hkm : 0 < (Fintype.card ι : ℝ) - 1 := by linarith
    have hq : 0 < (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) := by positivity
    apply (mul_left_cancel₀ (ne_of_gt hq))
    calc
      _ = ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) * t := hmargin
      _ = _ := by dsimp [t]; ring
  · have hsum : (∑ k, ∑ i, (ce (logits W b (H k i)) k -
        (ceFloor (Fintype.card ι) t - ceSlope (Fintype.card ι) t *
          (margin (logits W b (H k i)) k - t)))) = 0 := by
      have hid := lp_sum_tangent W H b t
      simp only [Finset.sum_sub_distrib] at hid ⊢
      rw [hid, he, hmargin]
      ring
    have hnon (k : ι) (i : κ) : 0 ≤ ce (logits W b (H k i)) k -
        (ceFloor (Fintype.card ι) t - ceSlope (Fintype.card ι) t *
          (margin (logits W b (H k i)) k - t)) := sub_nonneg.mpr (ceFloor_sub_le_ce hK _ k t)
    intro k i
    have hk := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => Finset.sum_nonneg (fun i _ => hnon k i))).1 hsum k (Finset.mem_univ k)
    exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => hnon k i)).1 hk i (Finset.mem_univ i))


/-! ### The lower bound -/

/-- **Lower bound.** Every feasible point of the layer-peeled model, with an arbitrary bias, has
risk at least `minRisk K E_W E_H`. -/
theorem minRisk_le_risk (hK : 2 ≤ Fintype.card ι) [Nonempty κ] (hEW : 0 ≤ EW) (hEH : 0 ≤ EH)
    (hF : Feasible EW EH W H) (b : ι → ℝ) :
    minRisk (Fintype.card ι) EW EH ≤ risk W H b := by
  let t := (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) * Real.sqrt (EW * EH)
  have hm := lp_margin_bound hK hEW hEH hF b
  have ht := lp_tangent_sum_le hK W H b t
  have hs := ceSlope_pos hK t
  have hn : 0 < (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [risk, le_div_iff₀ (mul_pos (lp_card_pos hK) hn)]
  change ceFloor (Fintype.card ι) t * _ ≤ _
  have hp : ceSlope (Fintype.card ι) t *
      ((∑ k, ∑ i, margin (logits W b (H k i)) k) -
        ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) * t) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr hm)
  linarith

/-- If a feasible point attains the lower bound, every logit gap equals
`(K/(K-1)) √(E_W E_H)`. -/
theorem logits_sub_eq_of_risk_eq (hK : 2 ≤ Fintype.card ι) [Nonempty κ] (hEW : 0 ≤ EW)
    (hEH : 0 ≤ EH) (hF : Feasible EW EH W H) (h : risk W H b = minRisk (Fintype.card ι) EW EH)
    (k : ι) (i : κ) (j : ι) (hj : j ≠ k) :
    logits W b (H k i) k - logits W b (H k i) j =
      (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) * Real.sqrt (EW * EH) := by
  exact (ce_eq_ceFloor_sub_iff hK _ k _).1
    ((lp_equality_data hK hEW hEH hF h).2 k i) j hj

/-! ### Neural-collapse configurations attain the bound -/

omit [DecidableEq ι] in
theorem IsCollapsed.feasible (hc : IsCollapsed EW EH W H) (hK : 2 ≤ Fintype.card ι) [Nonempty κ]
    (hEW : 0 ≤ EW) (hEH : 0 ≤ EH) : Feasible EW EH W H := by
  rcases hc with ⟨M, hM, hW, hH⟩
  have hK0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card ι ≠ 0)
  have hn0 : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hw (k : ι) : ‖W k‖ ^ 2 = EW := by
    rw [hW, norm_smul, hM.norm_eq, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hEW]
  have hh (k : ι) (i : κ) : ‖H k i‖ ^ 2 = EH := by
    rw [hH, norm_smul, hM.norm_eq, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hEH]
  simp [Feasible, hw, hh, hn0, hK0]

/-- A neural-collapse configuration with a constant bias has risk exactly `minRisk`. -/
theorem IsCollapsed.risk_eq (hc : IsCollapsed EW EH W H) (hK : 2 ≤ Fintype.card ι) [Nonempty κ]
    (hEW : 0 ≤ EW) (c : ℝ) :
    risk W H (fun _ => c) = minRisk (Fintype.card ι) EW EH := by
  rcases hc with ⟨M, hM, hW, hH⟩
  have hK0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card ι ≠ 0)
  have hKm : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hK
    linarith
  have hn0 : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc (k : ι) (i : κ) : ce (logits W (fun _ => c) (H k i)) k =
      minRisk (Fintype.card ι) EW EH := by
    apply ce_eq_ceFloor_of_forall_sub_eq
    intro j hj
    simp only [logits, hW, hH, real_inner_smul_left, real_inner_smul_right,
      hM.inner_self, hM.inner_of_ne hj]
    rw [Real.sqrt_mul hEW]
    field_simp
    ring
  simp only [risk, hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

omit [DecidableEq ι] [Fintype κ] in
/-- In a neural-collapse configuration the features are the classifiers rescaled by
`√(E_H / E_W)` (the form `h_{k,i} = C w_k` of Fang–He–Long–Su, Theorem 1). -/
theorem IsCollapsed.feature_eq_smul_classifier (hc : IsCollapsed EW EH W H) (hEW : 0 < EW)
    (hEH : 0 ≤ EH) (k : ι) (i : κ) : H k i = Real.sqrt (EH / EW) • W k := by
  rcases hc with ⟨M, hM, hW, hH⟩
  rw [hH, hW, smul_smul, Real.sqrt_div hEH,
    div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.2 hEW))]

private lemma lp_gram_of_gaps (hK : 2 ≤ Fintype.card ι) {c t : ℝ} (hc : 0 < c)
    (hWsum : ∑ k, W k = 0) (henergy : (∑ k, ‖W k‖ ^ 2) = (Fintype.card ι : ℝ) * EW)
    (ht : ((Fintype.card ι : ℝ) - 1) * t = (Fintype.card ι : ℝ) * c * EW)
    (hg : ∀ k j, j ≠ k → c * ‖W k‖ ^ 2 - c * ⟪W j, W k⟫_ℝ + b k - b j = t) :
    (∀ k, ‖W k‖ ^ 2 = EW) ∧ (∀ k l, b k = b l) ∧
      ∀ k l, k ≠ l → ⟪W k, W l⟫_ℝ = -EW / ((Fintype.card ι : ℝ) - 1) := by
  have hk := lp_card_pos hK
  have hkm : 0 < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hK
    linarith
  have hgall (k j : ι) :
      (c * ‖W k‖ ^ 2 - c * ⟪W j, W k⟫_ℝ + b k - b j) + (if j = k then t else 0) = t := by
    by_cases hj : j = k
    · subst j
      simp
    · simp [hj, hg k j hj]
  have hsum (k : ι) : (Fintype.card ι : ℝ) * (c * ‖W k‖ ^ 2 + b k) -
      ∑ j, b j = ((Fintype.card ι : ℝ) - 1) * t := by
    have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => hgall k j)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← sum_inner, hWsum, inner_zero_left, mul_zero, sub_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at hh
    linarith
  have hcommon (k l : ι) : c * ‖W k‖ ^ 2 + b k = c * ‖W l‖ ^ 2 + b l := by
    have hmul : (Fintype.card ι : ℝ) * (c * ‖W k‖ ^ 2 + b k) =
        (Fintype.card ι : ℝ) * (c * ‖W l‖ ^ 2 + b l) := by linarith [hsum k, hsum l]
    exact (mul_left_cancel₀ hk.ne') hmul
  have hb (k l : ι) : b k = b l := by
    by_cases hkl : k = l
    · rw [hkl]
    · have h1 := hg k l (Ne.symm hkl)
      have h2 := hg l k hkl
      rw [real_inner_comm] at h2
      linarith [hcommon k l]
  have hnorm (k : ι) : ‖W k‖ ^ 2 = EW := by
    have hn (l : ι) : ‖W l‖ ^ 2 = ‖W k‖ ^ 2 := by
      have hh := hcommon l k
      rw [hb l k] at hh
      nlinarith
    have he := henergy
    simp only [hn, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he
    exact (mul_left_cancel₀ hk.ne') he
  refine ⟨hnorm, hb, ?_⟩
  intro k l hkl
  have hh := hg l k hkl
  rw [hnorm, hb l k] at hh
  have hz : c * (((Fintype.card ι : ℝ) - 1) * ⟪W k, W l⟫_ℝ + EW) = 0 := by
    nlinarith
  have hz' := (mul_eq_zero.mp hz).resolve_left hc.ne'
  apply (eq_div_iff hkm.ne').2
  linarith


/-! ### Equality case -/

/-- **Equality case.** A feasible point (with positive energies and any bias) attaining the lower
bound is a neural-collapse configuration, and its bias is constant. -/
theorem isCollapsed_of_risk_eq (hK : 2 ≤ Fintype.card ι) [Nonempty κ] (hEW : 0 < EW)
    (hEH : 0 < EH) (hF : Feasible EW EH W H)
    (h : risk W H b = minRisk (Fintype.card ι) EW EH) :
    IsCollapsed EW EH W H ∧ ∀ k l, b k = b l := by
  obtain ⟨henergy, hm, hH⟩ := lp_interaction_eq hK hEW hEH hF
    (lp_equality_data hK hEW.le hEH.le hF h).1
  obtain ⟨hc, hc2, hcs⟩ := lp_scale_facts hEW hEH
  let c := Real.sqrt (EH / EW)
  let t := (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) * Real.sqrt (EW * EH)
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  have hsumH : ∑ k, H k i₀ = 0 := by
    have hh := hm i₀
    exact (smul_eq_zero.mp hh).resolve_left (inv_ne_zero (lp_card_pos hK).ne')
  have hsumW : ∑ k, W k = 0 := by
    have hh : c • ∑ k, W k = 0 := by
      rw [Finset.smul_sum]
      simpa only [hH] using hsumH
    exact (smul_eq_zero.mp hh).resolve_left hc.ne'
  have hg (k j : ι) (hj : j ≠ k) :
      c * ‖W k‖ ^ 2 - c * ⟪W j, W k⟫_ℝ + b k - b j = t := by
    have hh := logits_sub_eq_of_risk_eq hK hEW.le hEH.le hF h k i₀ j hj
    simp only [logits, hH, real_inner_smul_right, real_inner_self_eq_norm_sq] at hh
    dsimp [c, t]
    linarith
  have hkm : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hK
    linarith
  have hce : c * EW = Real.sqrt (EW * EH) := by nlinarith
  have ht : ((Fintype.card ι : ℝ) - 1) * t = (Fintype.card ι : ℝ) * c * EW := by
    dsimp [t]
    rw [mul_assoc (Fintype.card ι : ℝ) c EW, hce]
    field_simp
  obtain ⟨hnorm, hb, hinner⟩ := lp_gram_of_gaps hK hc hsumW henergy ht hg
  have hs : Real.sqrt EW ≠ 0 := (Real.sqrt_pos.2 hEW).ne'
  let M : ι → E := fun k => (Real.sqrt EW)⁻¹ • W k
  have hM : IsSimplexETF M := by
    constructor
    · intro k
      have hn : ‖W k‖ = Real.sqrt EW := by
        rw [← hnorm k, Real.sqrt_sq (norm_nonneg _)]
      simp [M, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg EW), hn, hs]
    · intro k l hkl
      dsimp [M]
      rw [real_inner_smul_left, real_inner_smul_right, hinner k l hkl]
      calc
        _ = (Real.sqrt EW ^ 2)⁻¹ * (-EW / ((Fintype.card ι : ℝ) - 1)) := by ring
        _ = _ := by rw [Real.sq_sqrt hEW.le]; field_simp
  refine ⟨⟨M, hM, ?_, ?_⟩, hb⟩
  · intro k
    simp [M, smul_smul, hs]
  · intro k i
    rw [hH]
    dsimp [M]
    rw [smul_smul, Real.sqrt_div hEH.le]
    congr 1

/-- The bias of a feasible point attaining the lower bound is constant, also in the degenerate
case `E_W E_H = 0`. -/
theorem bias_const_of_risk_eq (hK : 2 ≤ Fintype.card ι) [Nonempty κ] (hEW : 0 ≤ EW)
    (hEH : 0 ≤ EH) (hF : Feasible EW EH W H)
    (h : risk W H b = minRisk (Fintype.card ι) EW EH) : ∀ k l, b k = b l := by
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  rcases hEW.eq_or_lt with he | he
  · subst EW
    intro k l
    by_cases hkl : k = l
    · rw [hkl]
    · have hh := logits_sub_eq_of_risk_eq hK (le_refl 0) hEH hF h k i₀ l (Ne.symm hkl)
      simpa [logits, lp_zero_W hK hF, sub_eq_zero] using hh
  rcases hEH.eq_or_lt with hh | hh
  · subst EH
    intro k l
    by_cases hkl : k = l
    · rw [hkl]
    · have hh := logits_sub_eq_of_risk_eq hK he.le (le_refl 0) hF h k i₀ l (Ne.symm hkl)
      simpa [logits, lp_zero_H hK hF, sub_eq_zero] using hh
  exact (isCollapsed_of_risk_eq hK he hh hF h).2

/-! ### Global minimizers: Theorem 1 of Fang–He–Long–Su -/

/-- The value of the layer-peeled model at a global minimizer is `minRisk`, provided a simplex
ETF of `K` vectors exists in `E`. -/
theorem IsLPMinimizer.risk_eq (hmin : IsLPMinimizer EW EH W H) (hK : 2 ≤ Fintype.card ι)
    [Nonempty κ] (hEW : 0 ≤ EW) (hEH : 0 ≤ EH) (hETF : ∃ M : ι → E, IsSimplexETF M) :
    risk W H 0 = minRisk (Fintype.card ι) EW EH := by
  rcases hETF with ⟨M, hM⟩
  have hc : IsCollapsed EW EH (fun k => Real.sqrt EW • M k)
      (fun k (_ : κ) => Real.sqrt EH • M k) := ⟨M, hM, fun _ => rfl, fun _ _ => rfl⟩
  apply le_antisymm
  · simpa only [show (0 : ι → ℝ) = (fun _ => 0) from rfl, hc.risk_eq hK hEW 0] using hmin.2 _ _ (hc.feasible hK hEW hEH)
  · exact minRisk_le_risk hK hEW hEH hmin.1 0

/-- **Fang–He–Long–Su, Theorem 1 (balanced cross-entropy layer-peeled model).**
Provided a simplex ETF of `K` vectors exists in `E` (that is, `K ≤ dim E + 1`), the global
minimizers are exactly the neural-collapse configurations. The paper's theorem states the
implication from left to right; the converse is the attainment step of its proof. -/
theorem isLPMinimizer_iff_isCollapsed (hK : 2 ≤ Fintype.card ι) [Nonempty κ] (hEW : 0 < EW)
    (hEH : 0 < EH) (hETF : ∃ M : ι → E, IsSimplexETF M) (W : ι → E) (H : ι → κ → E) :
    IsLPMinimizer EW EH W H ↔ IsCollapsed EW EH W H := by
  constructor
  · intro hm
    exact (isCollapsed_of_risk_eq hK hEW hEH hm.1
      (hm.risk_eq hK hEW.le hEH.le hETF)).1
  · intro hc
    refine ⟨hc.feasible hK hEW.le hEH.le, ?_⟩
    intro W' H' hf
    rw [show (0 : ι → ℝ) = (fun _ => 0) from rfl, hc.risk_eq hK hEW.le]
    exact minRisk_le_risk hK hEW.le hEH.le hf 0

/-- The same statement with a free bias: the global minimizers are the neural-collapse
configurations with a constant bias. -/
theorem isLPMinimizerBias_iff (hK : 2 ≤ Fintype.card ι) [Nonempty κ] (hEW : 0 < EW)
    (hEH : 0 < EH) (hETF : ∃ M : ι → E, IsSimplexETF M) (W : ι → E) (H : ι → κ → E)
    (b : ι → ℝ) :
    IsLPMinimizerBias EW EH W H b ↔ IsCollapsed EW EH W H ∧ ∀ k l, b k = b l := by
  constructor
  · intro hm
    rcases hETF with ⟨M, hM⟩
    have hc : IsCollapsed EW EH (fun k => Real.sqrt EW • M k)
        (fun k (_ : κ) => Real.sqrt EH • M k) := ⟨M, hM, fun _ => rfl, fun _ _ => rfl⟩
    apply isCollapsed_of_risk_eq hK hEW hEH hm.1
    apply le_antisymm
    · have ht := hm.2 _ _ (fun _ => 0) (hc.feasible hK hEW.le hEH.le)
      rwa [hc.risk_eq hK hEW.le] at ht
    · exact minRisk_le_risk hK hEW.le hEH.le hm.1 b
  · rintro ⟨hc, hb⟩
    haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨k⟩ := ‹Nonempty ι›
    have hb' : b = fun _ => b k := funext (fun l => hb l k)
    refine ⟨hc.feasible hK hEW.le hEH.le, ?_⟩
    intro W' H' b' hf
    rw [hb', hc.risk_eq hK hEW.le]
    exact minRisk_le_risk hK hEW.le hEH.le hf b' 

/-- **Non-vacuity.** Global minimizers of the layer-peeled model exist. -/
theorem exists_isLPMinimizer (hK : 2 ≤ Fintype.card ι) [Nonempty κ] (hEW : 0 ≤ EW)
    (hEH : 0 ≤ EH) (hETF : ∃ M : ι → E, IsSimplexETF M) :
    ∃ (W : ι → E) (H : ι → κ → E), IsLPMinimizer EW EH W H := by
  rcases hETF with ⟨M, hM⟩
  have hc : IsCollapsed EW EH (fun k => Real.sqrt EW • M k)
      (fun k (_ : κ) => Real.sqrt EH • M k) := ⟨M, hM, fun _ => rfl, fun _ _ => rfl⟩
  refine ⟨_, _, hc.feasible hK hEW hEH, ?_⟩
  intro W' H' hf
  rw [show (0 : ι → ℝ) = (fun _ => 0) from rfl, hc.risk_eq hK hEW]
  exact minRisk_le_risk hK hEW hEH hf 0

/-! ### The three neural-collapse properties -/

/-- **NC1 (within-class variability collapse).** At a global minimizer every feature equals its
class mean. -/
theorem IsLPMinimizer.nc1 (hmin : IsLPMinimizer EW EH W H) (hK : 2 ≤ Fintype.card ι)
    [Nonempty κ] (hEW : 0 < EW) (hEH : 0 < EH) (hETF : ∃ M : ι → E, IsSimplexETF M)
    (k : ι) (i : κ) : H k i = classMean H k := by
  rcases (isLPMinimizer_iff_isCollapsed hK hEW hEH hETF W H).1 hmin with
    ⟨M, hM, hW, hH⟩
  have hn0 : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [classMean, hH, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hn0]

/-- **NC2 (convergence to a simplex ETF).** At a global minimizer the class means, divided by
their common norm `√E_H`, form a simplex ETF. -/
theorem IsLPMinimizer.nc2 (hmin : IsLPMinimizer EW EH W H) (hK : 2 ≤ Fintype.card ι)
    [Nonempty κ] (hEW : 0 < EW) (hEH : 0 < EH) (hETF : ∃ M : ι → E, IsSimplexETF M) :
    IsSimplexETF fun k => (Real.sqrt EH)⁻¹ • classMean H k := by
  rcases (isLPMinimizer_iff_isCollapsed hK hEW hEH hETF W H).1 hmin with
    ⟨M, hM, hW, hH⟩
  have hn0 : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hs0 := ne_of_gt (Real.sqrt_pos.2 hEH)
  simpa [classMean, hH, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hn0, hs0] using hM

/-- NC2, spelled out: the class means have the same norm `√E_H`, pairwise inner products
`-E_H/(K-1)` (so pairwise cosines `-1/(K-1)`), and global mean zero. -/
theorem IsLPMinimizer.nc2' (hmin : IsLPMinimizer EW EH W H) (hK : 2 ≤ Fintype.card ι)
    [Nonempty κ] (hEW : 0 < EW) (hEH : 0 < EH) (hETF : ∃ M : ι → E, IsSimplexETF M) :
    (∀ k, ‖classMean H k‖ = Real.sqrt EH) ∧
      (∀ k l, k ≠ l →
        ⟪classMean H k, classMean H l⟫_ℝ = -EH / ((Fintype.card ι : ℝ) - 1)) ∧
      ∑ k, classMean H k = 0 := by
  rcases (isLPMinimizer_iff_isCollapsed hK hEW hEH hETF W H).1 hmin with
    ⟨M, hM, hW, hH⟩
  have hn0 : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hm (k : ι) : classMean H k = Real.sqrt EH • M k := by
    simp [classMean, hH, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hn0]
  refine ⟨?_, ?_, ?_⟩
  · intro k
    simp [hm, norm_smul, hM.norm_eq, Real.norm_eq_abs, Real.sqrt_nonneg]
  · intro k l hkl
    rw [hm, hm, real_inner_smul_left, real_inner_smul_right, hM.inner_of_ne hkl]
    calc
      _ = -(Real.sqrt EH ^ 2) / ((Fintype.card ι : ℝ) - 1) := by ring
      _ = _ := by rw [Real.sq_sqrt hEH.le]
  · simp only [hm, ← Finset.smul_sum, hM.sum_eq_zero hK, smul_zero]

/-- **NC3 (self-duality).** At a global minimizer each classifier row is the positive multiple
`√(E_W / E_H)` of the corresponding class mean. -/
theorem IsLPMinimizer.nc3 (hmin : IsLPMinimizer EW EH W H) (hK : 2 ≤ Fintype.card ι)
    [Nonempty κ] (hEW : 0 < EW) (hEH : 0 < EH) (hETF : ∃ M : ι → E, IsSimplexETF M) (k : ι) :
    W k = Real.sqrt (EW / EH) • classMean H k := by
  rcases (isLPMinimizer_iff_isCollapsed hK hEW hEH hETF W H).1 hmin with
    ⟨M, hM, hW, hH⟩
  have hn0 : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hm : classMean H k = Real.sqrt EH • M k := by
    simp [classMean, hH, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hn0]
  rw [hW, hm, smul_smul, Real.sqrt_div hEW.le,
    div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.2 hEH))]

end NeuralCollapse
