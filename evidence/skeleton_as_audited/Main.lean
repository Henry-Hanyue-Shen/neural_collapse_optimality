import NeuralCollapse.LuSteinerberger
import NeuralCollapse.Regularized

/-!
# Neural collapse: the headline theorems in explicit form

This file restates the main results for `K` classes `Fin K`, `n` examples per class `Fin n` and
features in `ℝ^p = EuclideanSpace ℝ (Fin p)`, with every objective written out explicitly, so that
the statements can be compared with the papers without unfolding any definition other than
`NeuralCollapse.IsSimplexETF` (unit vectors with pairwise inner products `-1/(K-1)`).

* `fang_he_long_su_theorem_1`: Fang, He, Long, Su (PNAS 2021, arXiv:2101.12699), Theorem 1.
* `neural_collapse_nc1_nc2_nc3`: the three neural-collapse properties at a global minimizer.
* `lu_steinerberger_theorem_1`: Lu, Steinerberger (arXiv:2012.08465), Theorem 1.
* `zhu_et_al_theorem_3_1`: Zhu, Ding, Zhou, Li, You, Sulam, Qu (NeurIPS 2021, arXiv:2105.02375),
  Theorem 3.1.
* `*_exists`: each minimisation problem has a global minimizer, so no statement is vacuous.
-/

open scoped InnerProductSpace

namespace NeuralCollapse

/-- Cross-entropy objective of the layer-peeled model, written out:
`(1/(K n)) ∑ₖ ∑ᵢ -log (exp ⟪w_k, h_{k,i}⟫ / ∑ⱼ exp ⟪w_j, h_{k,i}⟫)`. -/
noncomputable def lpObjective {K n p : ℕ} (W : Fin K → EuclideanSpace ℝ (Fin p))
    (H : Fin K → Fin n → EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / ((K : ℝ) * (n : ℝ))) *
    ∑ k, ∑ i, -Real.log (Real.exp ⟪W k, H k i⟫_ℝ / ∑ j, Real.exp ⟪W j, H k i⟫_ℝ)

/-- Constraints of the layer-peeled model, written out:
`(1/K) ∑ₖ ‖w_k‖² ≤ E_W` and `(1/K) ∑ₖ (1/n) ∑ᵢ ‖h_{k,i}‖² ≤ E_H`. -/
def lpFeasible {K n p : ℕ} (EW EH : ℝ) (W : Fin K → EuclideanSpace ℝ (Fin p))
    (H : Fin K → Fin n → EuclideanSpace ℝ (Fin p)) : Prop :=
  (1 / (K : ℝ)) * ∑ k, ‖W k‖ ^ 2 ≤ EW ∧
    (1 / (K : ℝ)) * ∑ k, (1 / (n : ℝ)) * ∑ i, ‖H k i‖ ^ 2 ≤ EH

/-- Global minimizer of the layer-peeled model, written out. -/
def lpIsMinimizer {K n p : ℕ} (EW EH : ℝ) (W : Fin K → EuclideanSpace ℝ (Fin p))
    (H : Fin K → Fin n → EuclideanSpace ℝ (Fin p)) : Prop :=
  lpFeasible EW EH W H ∧
    ∀ (W' : Fin K → EuclideanSpace ℝ (Fin p)) (H' : Fin K → Fin n → EuclideanSpace ℝ (Fin p)),
      lpFeasible EW EH W' H' → lpObjective W H ≤ lpObjective W' H'

/-- **Fang–He–Long–Su, Theorem 1.** For `K ≥ 2` classes, `n ≥ 1` examples per class, feature
dimension `p ≥ K - 1` and energies `E_W, E_H > 0`: `(W, H)` is a global minimizer of the
cross-entropy layer-peeled model if and only if there is a simplex ETF `M` with
`h_{k,i} = √E_H • m_k` and `w_k = √E_W • m_k`, equivalently `h_{k,i} = √(E_H/E_W) • w_k = √E_H • m_k`. -/
theorem fang_he_long_su_theorem_1 {K n p : ℕ} (hK : 2 ≤ K) (hn : 1 ≤ n) (hp : K ≤ p + 1)
    {EW EH : ℝ} (hEW : 0 < EW) (hEH : 0 < EH) (W : Fin K → EuclideanSpace ℝ (Fin p))
    (H : Fin K → Fin n → EuclideanSpace ℝ (Fin p)) :
    lpIsMinimizer EW EH W H ↔
      ∃ M : Fin K → EuclideanSpace ℝ (Fin p), IsSimplexETF M ∧
        (∀ k i, H k i = Real.sqrt EH • M k) ∧ ∀ k i, H k i = Real.sqrt (EH / EW) • W k := by
  sorry

/-- The layer-peeled model has a global minimizer, and its minimal value is
`log (1 + (K-1) exp (-(K/(K-1)) √(E_W E_H)))`. -/
theorem fang_he_long_su_exists {K n p : ℕ} (hK : 2 ≤ K) (hn : 1 ≤ n) (hp : K ≤ p + 1)
    {EW EH : ℝ} (hEW : 0 < EW) (hEH : 0 < EH) :
    ∃ (W : Fin K → EuclideanSpace ℝ (Fin p)) (H : Fin K → Fin n → EuclideanSpace ℝ (Fin p)),
      lpIsMinimizer EW EH W H ∧
        lpObjective W H =
          Real.log (1 + ((K : ℝ) - 1) *
            Real.exp (-((K : ℝ) / ((K : ℝ) - 1) * Real.sqrt (EW * EH)))) := by
  sorry

/-- **NC1–NC3 at every global minimizer** of the cross-entropy layer-peeled model. With
`μ_k = (1/n) ∑ᵢ h_{k,i}` the class means:

* NC1: every feature equals its class mean, `h_{k,i} = μ_k`;
* NC2: the class means have equal norms `√E_H`, pairwise cosines `-1/(K-1)` (inner products
  `-E_H/(K-1)`) and global mean zero; equivalently `μ_k / √E_H` is a simplex ETF;
* NC3: each classifier row is a positive multiple of its class mean, `w_k = √(E_W/E_H) • μ_k`. -/
theorem neural_collapse_nc1_nc2_nc3 {K n p : ℕ} (hK : 2 ≤ K) (hn : 1 ≤ n) (hp : K ≤ p + 1)
    {EW EH : ℝ} (hEW : 0 < EW) (hEH : 0 < EH) (W : Fin K → EuclideanSpace ℝ (Fin p))
    (H : Fin K → Fin n → EuclideanSpace ℝ (Fin p)) (hmin : lpIsMinimizer EW EH W H) :
    (∀ k i, H k i = (1 / (n : ℝ)) • ∑ i', H k i') ∧
      ((∀ k, ‖(1 / (n : ℝ)) • ∑ i, H k i‖ = Real.sqrt EH) ∧
        (∀ k l, k ≠ l →
          ⟪(1 / (n : ℝ)) • ∑ i, H k i, (1 / (n : ℝ)) • ∑ i, H l i⟫_ℝ = -EH / ((K : ℝ) - 1)) ∧
        (∑ k, (1 / (n : ℝ)) • ∑ i, H k i = 0) ∧
        IsSimplexETF fun k => (1 / Real.sqrt EH) • ((1 / (n : ℝ)) • ∑ i, H k i)) ∧
      ∀ k, W k = Real.sqrt (EW / EH) • ((1 / (n : ℝ)) • ∑ i, H k i) := by
  sorry

/-- **Lu–Steinerberger, Theorem 1.** For `n ≥ 2` and `d ≥ n - 1`: among all families of unit
vectors `u, v : Fin n → ℝ^d`, the pair `(u, v)` minimises
`∑ᵢ log ((∑ⱼ exp ⟪v_j, u_i⟫) / exp ⟪v_i, u_i⟫)` if and only if `u` is a simplex ETF and
`v = u`. -/
theorem lu_steinerberger_theorem_1 {n d : ℕ} (hn : 2 ≤ n) (hd : n ≤ d + 1)
    (u v : Fin n → EuclideanSpace ℝ (Fin d)) (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1) :
    (∀ u' v' : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, ‖u' i‖ = 1) → (∀ i, ‖v' i‖ = 1) →
        ∑ i, Real.log ((∑ j, Real.exp ⟪v j, u i⟫_ℝ) / Real.exp ⟪v i, u i⟫_ℝ) ≤
          ∑ i, Real.log ((∑ j, Real.exp ⟪v' j, u' i⟫_ℝ) / Real.exp ⟪v' i, u' i⟫_ℝ)) ↔
      IsSimplexETF u ∧ v = u := by
  sorry

/-- Weight-decay regularised objective of Zhu et al., written out:
`(1/(K n)) ∑ₖ ∑ᵢ -log (exp (⟪w_k, h_{k,i}⟫ + b_k) / ∑ⱼ exp (⟪w_j, h_{k,i}⟫ + b_j))
  + (λ_W/2) ∑ₖ ‖w_k‖² + (λ_H/2) ∑ₖ ∑ᵢ ‖h_{k,i}‖² + (λ_b/2) ∑ₖ b_k²`. -/
noncomputable def ufmObjective {K n d : ℕ} (lW lH lb : ℝ) (W : Fin K → EuclideanSpace ℝ (Fin d))
    (H : Fin K → Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin K → ℝ) : ℝ :=
  (1 / ((K : ℝ) * (n : ℝ))) *
      ∑ k, ∑ i, -Real.log (Real.exp (⟪W k, H k i⟫_ℝ + b k) /
        ∑ j, Real.exp (⟪W j, H k i⟫_ℝ + b j)) +
    lW / 2 * ∑ k, ‖W k‖ ^ 2 + lH / 2 * ∑ k, ∑ i, ‖H k i‖ ^ 2 + lb / 2 * ∑ k, b k ^ 2

/-- **Zhu et al., Theorem 3.1 (Global Optimality Conditions).** For `K ≥ 2` classes, `n ≥ 1`
examples per class, feature dimension `d ≥ K - 1`, `λ_W, λ_H > 0` and `λ_b ≥ 0`: every global
minimizer `(W, H, b)` of the regularised objective satisfies, with `ρ = ∑ₖ ‖w_k‖²`,

* `‖w_k‖² = ρ/K` and `⟪w_k, w_l⟫ = -ρ/(K(K-1))` for `k ≠ l`
  (that is, `W Wᵀ = (ρ/(K-1)) (I - (1/K) 𝟙𝟙ᵀ)`);
* `h_{k,i} = √(λ_W/(λ_H n)) • w_k` and `∑ₖ h_{k,i} = 0`;
* `b` is constant, and `b = 0` or `λ_b = 0`. -/
theorem zhu_et_al_theorem_3_1 {K n d : ℕ} (hK : 2 ≤ K) (hn : 1 ≤ n) (hd : K ≤ d + 1)
    {lW lH lb : ℝ} (hlW : 0 < lW) (hlH : 0 < lH) (hlb : 0 ≤ lb)
    (W : Fin K → EuclideanSpace ℝ (Fin d)) (H : Fin K → Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin K → ℝ)
    (hmin : ∀ (W' : Fin K → EuclideanSpace ℝ (Fin d))
      (H' : Fin K → Fin n → EuclideanSpace ℝ (Fin d)) (b' : Fin K → ℝ),
      ufmObjective lW lH lb W H b ≤ ufmObjective lW lH lb W' H' b') :
    (∀ k, ‖W k‖ ^ 2 = (∑ l, ‖W l‖ ^ 2) / (K : ℝ)) ∧
      (∀ k l, k ≠ l → ⟪W k, W l⟫_ℝ = -(∑ m, ‖W m‖ ^ 2) / ((K : ℝ) * ((K : ℝ) - 1))) ∧
      (∀ k i, H k i = Real.sqrt (lW / (lH * (n : ℝ))) • W k) ∧
      (∀ i, ∑ k, H k i = 0) ∧
      ∃ b₀ : ℝ, (∀ k, b k = b₀) ∧ (b₀ = 0 ∨ lb = 0) := by
  sorry

/-- The regularised objective of Zhu et al. has a global minimizer. -/
theorem zhu_et_al_exists {K n d : ℕ} (hK : 2 ≤ K) (hn : 1 ≤ n) (hd : K ≤ d + 1)
    {lW lH lb : ℝ} (hlW : 0 < lW) (hlH : 0 < lH) (hlb : 0 ≤ lb) :
    ∃ (W : Fin K → EuclideanSpace ℝ (Fin d)) (H : Fin K → Fin n → EuclideanSpace ℝ (Fin d))
      (b : Fin K → ℝ),
      ∀ (W' : Fin K → EuclideanSpace ℝ (Fin d))
        (H' : Fin K → Fin n → EuclideanSpace ℝ (Fin d)) (b' : Fin K → ℝ),
        ufmObjective lW lH lb W H b ≤ ufmObjective lW lH lb W' H' b' := by
  sorry

/-- Non-trivial collapse in the regularised model: a global minimizer has `W ≠ 0` exactly when
`K² n λ_W λ_H < 1`, and then the rows of `W`, divided by their common norm, form a simplex
ETF. -/
theorem zhu_et_al_nontrivial {K n d : ℕ} (hK : 2 ≤ K) (hn : 1 ≤ n) (hd : K ≤ d + 1)
    {lW lH lb : ℝ} (hlW : 0 < lW) (hlH : 0 < lH) (hlb : 0 ≤ lb)
    (W : Fin K → EuclideanSpace ℝ (Fin d)) (H : Fin K → Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin K → ℝ)
    (hmin : ∀ (W' : Fin K → EuclideanSpace ℝ (Fin d))
      (H' : Fin K → Fin n → EuclideanSpace ℝ (Fin d)) (b' : Fin K → ℝ),
      ufmObjective lW lH lb W H b ≤ ufmObjective lW lH lb W' H' b') :
    (0 < ∑ k, ‖W k‖ ^ 2 ↔ (K : ℝ) ^ 2 * (n : ℝ) * lW * lH < 1) ∧
      (0 < ∑ k, ‖W k‖ ^ 2 →
        IsSimplexETF fun k => (1 / Real.sqrt ((∑ l, ‖W l‖ ^ 2) / (K : ℝ))) • W k) := by
  sorry

end NeuralCollapse
