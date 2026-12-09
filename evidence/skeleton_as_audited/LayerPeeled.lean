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

/-! ### The lower bound -/

/-- **Lower bound.** Every feasible point of the layer-peeled model, with an arbitrary bias, has
risk at least `minRisk K E_W E_H`. -/
theorem minRisk_le_risk (hK : 2 ≤ Fintype.card ι) [Nonempty κ] (hEW : 0 ≤ EW) (hEH : 0 ≤ EH)
    (hF : Feasible EW EH W H) (b : ι → ℝ) :
    minRisk (Fintype.card ι) EW EH ≤ risk W H b := by
  sorry

/-- If a feasible point attains the lower bound, every logit gap equals
`(K/(K-1)) √(E_W E_H)`. -/
theorem logits_sub_eq_of_risk_eq (hK : 2 ≤ Fintype.card ι) [Nonempty κ] (hEW : 0 ≤ EW)
    (hEH : 0 ≤ EH) (hF : Feasible EW EH W H) (h : risk W H b = minRisk (Fintype.card ι) EW EH)
    (k : ι) (i : κ) (j : ι) (hj : j ≠ k) :
    logits W b (H k i) k - logits W b (H k i) j =
      (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) * Real.sqrt (EW * EH) := by
  sorry

/-! ### Neural-collapse configurations attain the bound -/

theorem IsCollapsed.feasible (hc : IsCollapsed EW EH W H) (hK : 2 ≤ Fintype.card ι) [Nonempty κ]
    (hEW : 0 ≤ EW) (hEH : 0 ≤ EH) : Feasible EW EH W H := by
  sorry

/-- A neural-collapse configuration with a constant bias has risk exactly `minRisk`. -/
theorem IsCollapsed.risk_eq (hc : IsCollapsed EW EH W H) (hK : 2 ≤ Fintype.card ι) [Nonempty κ]
    (hEW : 0 ≤ EW) (hEH : 0 ≤ EH) (c : ℝ) :
    risk W H (fun _ => c) = minRisk (Fintype.card ι) EW EH := by
  sorry

/-- In a neural-collapse configuration the features are the classifiers rescaled by
`√(E_H / E_W)` (the form `h_{k,i} = C w_k` of Fang–He–Long–Su, Theorem 1). -/
theorem IsCollapsed.feature_eq_smul_classifier (hc : IsCollapsed EW EH W H) (hEW : 0 < EW)
    (hEH : 0 ≤ EH) (k : ι) (i : κ) : H k i = Real.sqrt (EH / EW) • W k := by
  sorry

/-! ### Equality case -/

/-- **Equality case.** A feasible point (with positive energies and any bias) attaining the lower
bound is a neural-collapse configuration, and its bias is constant. -/
theorem isCollapsed_of_risk_eq (hK : 2 ≤ Fintype.card ι) [Nonempty κ] (hEW : 0 < EW)
    (hEH : 0 < EH) (hF : Feasible EW EH W H)
    (h : risk W H b = minRisk (Fintype.card ι) EW EH) :
    IsCollapsed EW EH W H ∧ ∀ k l, b k = b l := by
  sorry

/-- The bias of a feasible point attaining the lower bound is constant, also in the degenerate
case `E_W E_H = 0`. -/
theorem bias_const_of_risk_eq (hK : 2 ≤ Fintype.card ι) [Nonempty κ] (hEW : 0 ≤ EW)
    (hEH : 0 ≤ EH) (hF : Feasible EW EH W H)
    (h : risk W H b = minRisk (Fintype.card ι) EW EH) : ∀ k l, b k = b l := by
  sorry

/-! ### Global minimizers: Theorem 1 of Fang–He–Long–Su -/

/-- The value of the layer-peeled model at a global minimizer is `minRisk`, provided a simplex
ETF of `K` vectors exists in `E`. -/
theorem IsLPMinimizer.risk_eq (hmin : IsLPMinimizer EW EH W H) (hK : 2 ≤ Fintype.card ι)
    [Nonempty κ] (hEW : 0 ≤ EW) (hEH : 0 ≤ EH) (hETF : ∃ M : ι → E, IsSimplexETF M) :
    risk W H 0 = minRisk (Fintype.card ι) EW EH := by
  sorry

/-- **Fang–He–Long–Su, Theorem 1 (balanced cross-entropy layer-peeled model).**
Provided a simplex ETF of `K` vectors exists in `E` (that is, `K ≤ dim E + 1`), the global
minimizers are exactly the neural-collapse configurations. -/
theorem isLPMinimizer_iff_isCollapsed (hK : 2 ≤ Fintype.card ι) [Nonempty κ] (hEW : 0 < EW)
    (hEH : 0 < EH) (hETF : ∃ M : ι → E, IsSimplexETF M) (W : ι → E) (H : ι → κ → E) :
    IsLPMinimizer EW EH W H ↔ IsCollapsed EW EH W H := by
  sorry

/-- The same statement with a free bias: the global minimizers are the neural-collapse
configurations with a constant bias. -/
theorem isLPMinimizerBias_iff (hK : 2 ≤ Fintype.card ι) [Nonempty κ] (hEW : 0 < EW)
    (hEH : 0 < EH) (hETF : ∃ M : ι → E, IsSimplexETF M) (W : ι → E) (H : ι → κ → E)
    (b : ι → ℝ) :
    IsLPMinimizerBias EW EH W H b ↔ IsCollapsed EW EH W H ∧ ∀ k l, b k = b l := by
  sorry

/-- **Non-vacuity.** Global minimizers of the layer-peeled model exist. -/
theorem exists_isLPMinimizer (hK : 2 ≤ Fintype.card ι) [Nonempty κ] (hEW : 0 ≤ EW)
    (hEH : 0 ≤ EH) (hETF : ∃ M : ι → E, IsSimplexETF M) :
    ∃ (W : ι → E) (H : ι → κ → E), IsLPMinimizer EW EH W H := by
  sorry

/-! ### The three neural-collapse properties -/

/-- **NC1 (within-class variability collapse).** At a global minimizer every feature equals its
class mean. -/
theorem IsLPMinimizer.nc1 (hmin : IsLPMinimizer EW EH W H) (hK : 2 ≤ Fintype.card ι)
    [Nonempty κ] (hEW : 0 < EW) (hEH : 0 < EH) (hETF : ∃ M : ι → E, IsSimplexETF M)
    (k : ι) (i : κ) : H k i = classMean H k := by
  sorry

/-- **NC2 (convergence to a simplex ETF).** At a global minimizer the class means, divided by
their common norm `√E_H`, form a simplex ETF. -/
theorem IsLPMinimizer.nc2 (hmin : IsLPMinimizer EW EH W H) (hK : 2 ≤ Fintype.card ι)
    [Nonempty κ] (hEW : 0 < EW) (hEH : 0 < EH) (hETF : ∃ M : ι → E, IsSimplexETF M) :
    IsSimplexETF fun k => (Real.sqrt EH)⁻¹ • classMean H k := by
  sorry

/-- NC2, spelled out: the class means have the same norm `√E_H`, pairwise inner products
`-E_H/(K-1)` (so pairwise cosines `-1/(K-1)`), and global mean zero. -/
theorem IsLPMinimizer.nc2' (hmin : IsLPMinimizer EW EH W H) (hK : 2 ≤ Fintype.card ι)
    [Nonempty κ] (hEW : 0 < EW) (hEH : 0 < EH) (hETF : ∃ M : ι → E, IsSimplexETF M) :
    (∀ k, ‖classMean H k‖ = Real.sqrt EH) ∧
      (∀ k l, k ≠ l →
        ⟪classMean H k, classMean H l⟫_ℝ = -EH / ((Fintype.card ι : ℝ) - 1)) ∧
      ∑ k, classMean H k = 0 := by
  sorry

/-- **NC3 (self-duality).** At a global minimizer each classifier row is the positive multiple
`√(E_W / E_H)` of the corresponding class mean. -/
theorem IsLPMinimizer.nc3 (hmin : IsLPMinimizer EW EH W H) (hK : 2 ≤ Fintype.card ι)
    [Nonempty κ] (hEW : 0 < EW) (hEH : 0 < EH) (hETF : ∃ M : ι → E, IsSimplexETF M) (k : ι) :
    W k = Real.sqrt (EW / EH) • classMean H k := by
  sorry

end NeuralCollapse
