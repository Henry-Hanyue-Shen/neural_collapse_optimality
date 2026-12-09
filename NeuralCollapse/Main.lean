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
* `fang_he_long_su_exists`, `lu_steinerberger_exists`, `zhu_et_al_exists`: each of the three
  minimisation problems has a global minimizer, so no statement is vacuous.
* `exists_isSimplexETF_fin_iff`: a simplex ETF of `K ≥ 2` vectors exists in `ℝ^p` exactly when
  `p ≥ K - 1`, so the dimension hypothesis is the right one.
* `zhu_et_al_nontrivial`: the threshold `K² n λ_W λ_H < 1` for a non-zero minimizer of the
  regularised problem (not in Zhu et al.; stated by Hong and Ling, arXiv:2309.09725,
  Theorem 3.1(c)).

Where a paper states only one implication, or leaves a hypothesis implicit, the docstring of the
corresponding theorem says so.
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

theorem main_exists_isSimplexETF {K p : ℕ} (hK : 2 ≤ K) (hp : K ≤ p + 1) :
    ∃ M : Fin K → EuclideanSpace ℝ (Fin p), IsSimplexETF M := by
  apply exists_isSimplexETF (by simpa only [Fintype.card_fin] using hK)
  simpa only [Fintype.card_fin, finrank_euclideanSpace_fin] using hp

theorem lpObjective_eq_risk {K n p : ℕ}
    (W : Fin K → EuclideanSpace ℝ (Fin p))
    (H : Fin K → Fin n → EuclideanSpace ℝ (Fin p)) :
    lpObjective W H = risk W H 0 := by
  simp only [lpObjective, risk, logits, ce, Pi.zero_apply, add_zero,
    Fintype.card_fin, div_eq_mul_inv, mul_one, mul_comm]

theorem lpFeasible_iff_feasible {K n p : ℕ} (EW EH : ℝ)
    (W : Fin K → EuclideanSpace ℝ (Fin p))
    (H : Fin K → Fin n → EuclideanSpace ℝ (Fin p)) :
    lpFeasible EW EH W H ↔ Feasible EW EH W H := by
  simp only [lpFeasible, Feasible, Fintype.card_fin, div_eq_mul_inv, mul_one, mul_comm]

theorem lpIsMinimizer_iff_isLPMinimizer {K n p : ℕ} (EW EH : ℝ)
    (W : Fin K → EuclideanSpace ℝ (Fin p))
    (H : Fin K → Fin n → EuclideanSpace ℝ (Fin p)) :
    lpIsMinimizer EW EH W H ↔ IsLPMinimizer EW EH W H := by
  simp only [lpIsMinimizer, IsLPMinimizer, lpFeasible_iff_feasible, lpObjective_eq_risk]

theorem main_isCollapsed_iff {K n p : ℕ} (hn : 1 ≤ n)
    {EW EH : ℝ} (hEW : 0 < EW) (hEH : 0 < EH)
    (W : Fin K → EuclideanSpace ℝ (Fin p))
    (H : Fin K → Fin n → EuclideanSpace ℝ (Fin p)) :
    IsCollapsed EW EH W H ↔
      ∃ M : Fin K → EuclideanSpace ℝ (Fin p), IsSimplexETF M ∧
        (∀ k i, H k i = Real.sqrt EH • M k) ∧
        ∀ k i, H k i = Real.sqrt (EH / EW) • W k := by
  constructor
  · intro hc
    have hHW := hc.feature_eq_smul_classifier hEW hEH.le
    obtain ⟨M, hM, _, hH⟩ := hc
    exact ⟨M, hM, hH, hHW⟩
  · rintro ⟨M, hM, hH, hHW⟩
    refine ⟨M, hM, ?_, hH⟩
    intro k
    have hs : Real.sqrt (EH / EW) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 (div_pos hEH hEW))
    have hscale : (Real.sqrt (EH / EW))⁻¹ * Real.sqrt EH = Real.sqrt EW := by
      rw [Real.sqrt_div hEH.le, inv_div,
        div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.2 hEH))]
    calc
      W k = (Real.sqrt (EH / EW))⁻¹ • H k ⟨0, hn⟩ := by
        rw [hHW, smul_smul, inv_mul_cancel₀ hs, one_smul]
      _ = Real.sqrt EW • M k := by rw [hH, smul_smul, hscale]

/-- **Fang–He–Long–Su, Theorem 1.** For `K ≥ 2` classes, `n ≥ 1` examples per class, feature
dimension `p ≥ K - 1` and energies `E_W, E_H > 0`: `(W, H)` is a global minimizer of the
cross-entropy layer-peeled model if and only if there is a simplex ETF `M` with
`h_{k,i} = √E_H • m_k` and `w_k = √E_W • m_k`, equivalently `h_{k,i} = √(E_H/E_W) • w_k = √E_H • m_k`.

The theorem in the paper states the implication `⇒` ("any global minimizer obeys …"). The
converse `⇐` is the attainment step of its proof (SI: "Reversely, it is easy to verify …"); both
directions are proved here. `K ≥ 2` and `n ≥ 1` are implicit in the paper;
`E_W, E_H > 0` is stated where the model is introduced ("two positive scalars");
`p ≥ K - 1` is the standing assumption of its balanced section. -/
theorem fang_he_long_su_theorem_1 {K n p : ℕ} (hK : 2 ≤ K) (hn : 1 ≤ n) (hp : K ≤ p + 1)
    {EW EH : ℝ} (hEW : 0 < EW) (hEH : 0 < EH) (W : Fin K → EuclideanSpace ℝ (Fin p))
    (H : Fin K → Fin n → EuclideanSpace ℝ (Fin p)) :
    lpIsMinimizer EW EH W H ↔
      ∃ M : Fin K → EuclideanSpace ℝ (Fin p), IsSimplexETF M ∧
        (∀ k i, H k i = Real.sqrt EH • M k) ∧ ∀ k i, H k i = Real.sqrt (EH / EW) • W k := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [lpIsMinimizer_iff_isLPMinimizer,
    isLPMinimizer_iff_isCollapsed (by simpa only [Fintype.card_fin] using hK)
      hEW hEH (main_exists_isSimplexETF hK hp)]
  exact main_isCollapsed_iff hn hEW hEH W H

/-- The layer-peeled model has a global minimizer, and its minimal value is
`log (1 + (K-1) exp (-(K/(K-1)) √(E_W E_H)))`. -/
theorem fang_he_long_su_exists {K n p : ℕ} (hK : 2 ≤ K) (hn : 1 ≤ n) (hp : K ≤ p + 1)
    {EW EH : ℝ} (hEW : 0 < EW) (hEH : 0 < EH) :
    ∃ (W : Fin K → EuclideanSpace ℝ (Fin p)) (H : Fin K → Fin n → EuclideanSpace ℝ (Fin p)),
      lpIsMinimizer EW EH W H ∧
        lpObjective W H =
          Real.log (1 + ((K : ℝ) - 1) *
            Real.exp (-((K : ℝ) / ((K : ℝ) - 1) * Real.sqrt (EW * EH)))) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hK' : 2 ≤ Fintype.card (Fin K) := by simpa only [Fintype.card_fin] using hK
  have hETF := main_exists_isSimplexETF hK hp
  obtain ⟨W, H, hmin⟩ := exists_isLPMinimizer (κ := Fin n) hK' hEW.le hEH.le hETF
  refine ⟨W, H, (lpIsMinimizer_iff_isLPMinimizer EW EH W H).2 hmin, ?_⟩
  simpa only [lpObjective_eq_risk, minRisk, ceFloor, Fintype.card_fin] using
    hmin.risk_eq hK' hEW.le hEH.le hETF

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
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hK' : 2 ≤ Fintype.card (Fin K) := by simpa only [Fintype.card_fin] using hK
  have hETF := main_exists_isSimplexETF hK hp
  have hm := (lpIsMinimizer_iff_isLPMinimizer EW EH W H).1 hmin
  obtain ⟨hnorm, hinner, hsum⟩ := hm.nc2' hK' hEW hEH hETF
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa only [classMean, Fintype.card_fin, one_div] using hm.nc1 hK' hEW hEH hETF
  · simpa only [classMean, Fintype.card_fin, one_div] using hnorm
  · simpa only [classMean, Fintype.card_fin, one_div] using hinner
  · simpa only [classMean, Fintype.card_fin, one_div] using hsum
  · simpa only [classMean, Fintype.card_fin, one_div] using hm.nc2 hK' hEW hEH hETF
  · simpa only [classMean, Fintype.card_fin, one_div] using hm.nc3 hK' hEW hEH hETF

/-- **Lu–Steinerberger, Theorem 1.** For `n ≥ 2` and `d ≥ n - 1`: among all families of unit
vectors `u, v : Fin n → ℝ^d`, the pair `(u, v)` minimises
`∑ᵢ log ((∑ⱼ exp ⟪v_j, u_i⟫) / exp ⟪v_i, u_i⟫)` if and only if `u` is a simplex ETF and
`v = u`.

The paper says that the global minimum "corresponds to the case where" `u` is a simplex ETF and
`u = v`; this is read as `↔`, as in its proof. The hypothesis `n ≥ 2` is implicit in the paper and
is needed: for `n = 1` the objective is identically `0`. -/
theorem lu_steinerberger_theorem_1 {n d : ℕ} (hn : 2 ≤ n) (hd : n ≤ d + 1)
    (u v : Fin n → EuclideanSpace ℝ (Fin d)) (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1) :
    (∀ u' v' : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, ‖u' i‖ = 1) → (∀ i, ‖v' i‖ = 1) →
        ∑ i, Real.log ((∑ j, Real.exp ⟪v j, u i⟫_ℝ) / Real.exp ⟪v i, u i⟫_ℝ) ≤
          ∑ i, Real.log ((∑ j, Real.exp ⟪v' j, u' i⟫_ℝ) / Real.exp ⟪v' i, u' i⟫_ℝ)) ↔
      IsSimplexETF u ∧ v = u := by
  simpa only [IsLSMinimizer, lsLoss, hu, hv, implies_true, true_and] using
    isLSMinimizer_iff (by simpa only [Fintype.card_fin] using hn)
      (main_exists_isSimplexETF hn hd) u v

/-- The Lu–Steinerberger problem has a global minimizer, and its minimal value is
`n log (1 + (n-1) exp (-n/(n-1)))`. -/
theorem lu_steinerberger_exists {n d : ℕ} (hn : 2 ≤ n) (hd : n ≤ d + 1) :
    ∃ u v : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, ‖u i‖ = 1) ∧ (∀ i, ‖v i‖ = 1) ∧
      (∀ u' v' : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, ‖u' i‖ = 1) → (∀ i, ‖v' i‖ = 1) →
        ∑ i, Real.log ((∑ j, Real.exp ⟪v j, u i⟫_ℝ) / Real.exp ⟪v i, u i⟫_ℝ) ≤
          ∑ i, Real.log ((∑ j, Real.exp ⟪v' j, u' i⟫_ℝ) / Real.exp ⟪v' i, u' i⟫_ℝ)) ∧
      ∑ i, Real.log ((∑ j, Real.exp ⟪v j, u i⟫_ℝ) / Real.exp ⟪v i, u i⟫_ℝ) =
        (n : ℝ) * Real.log (1 + ((n : ℝ) - 1) * Real.exp (-((n : ℝ) / ((n : ℝ) - 1)))) := by
  obtain ⟨M, hM⟩ := main_exists_isSimplexETF hn hd
  have hK : 2 ≤ Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hn
  have hmin := (isLSMinimizer_iff hK ⟨M, hM⟩ M M).mpr ⟨hM, rfl⟩
  refine ⟨M, M, hM.1, hM.1, hmin.2, ?_⟩
  simpa only [lsLoss, Fintype.card_fin] using hmin.lsLoss_eq hK ⟨M, hM⟩

/-- A simplex ETF of `K ≥ 2` vectors exists in `ℝ^p` if and only if `p ≥ K - 1`. -/
theorem exists_isSimplexETF_fin_iff {K p : ℕ} (hK : 2 ≤ K) :
    (∃ M : Fin K → EuclideanSpace ℝ (Fin p), IsSimplexETF M) ↔ K ≤ p + 1 := by
  simpa only [Fintype.card_fin, finrank_euclideanSpace_fin] using
    (exists_isSimplexETF_iff (ι := Fin K) (E := EuclideanSpace ℝ (Fin p))
      (by simpa only [Fintype.card_fin] using hK))

/-- Weight-decay regularised objective of Zhu et al., written out:
`(1/(K n)) ∑ₖ ∑ᵢ -log (exp (⟪w_k, h_{k,i}⟫ + b_k) / ∑ⱼ exp (⟪w_j, h_{k,i}⟫ + b_j))
  + (λ_W/2) ∑ₖ ‖w_k‖² + (λ_H/2) ∑ₖ ∑ᵢ ‖h_{k,i}‖² + (λ_b/2) ∑ₖ b_k²`. -/
noncomputable def ufmObjective {K n d : ℕ} (lW lH lb : ℝ) (W : Fin K → EuclideanSpace ℝ (Fin d))
    (H : Fin K → Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin K → ℝ) : ℝ :=
  (1 / ((K : ℝ) * (n : ℝ))) *
      ∑ k, ∑ i, -Real.log (Real.exp (⟪W k, H k i⟫_ℝ + b k) /
        ∑ j, Real.exp (⟪W j, H k i⟫_ℝ + b j)) +
    lW / 2 * ∑ k, ‖W k‖ ^ 2 + lH / 2 * ∑ k, ∑ i, ‖H k i‖ ^ 2 + lb / 2 * ∑ k, b k ^ 2

theorem ufmObjective_eq_regObj {K n d : ℕ} (lW lH lb : ℝ)
    (W : Fin K → EuclideanSpace ℝ (Fin d))
    (H : Fin K → Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin K → ℝ) :
    ufmObjective lW lH lb W H b = regObj lW lH lb W H b := by
  simp only [ufmObjective, regObj, risk, logits, ce, Fintype.card_fin,
    div_eq_mul_inv, mul_one, mul_comm]

theorem ufm_minimizer_iff {K n d : ℕ} (lW lH lb : ℝ)
    (W : Fin K → EuclideanSpace ℝ (Fin d))
    (H : Fin K → Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin K → ℝ) :
    (∀ (W' : Fin K → EuclideanSpace ℝ (Fin d))
      (H' : Fin K → Fin n → EuclideanSpace ℝ (Fin d)) (b' : Fin K → ℝ),
      ufmObjective lW lH lb W H b ≤ ufmObjective lW lH lb W' H' b') ↔
        IsRegMinimizer lW lH lb W H b := by
  simp only [IsRegMinimizer, ufmObjective_eq_regObj]

/-- **Zhu et al., Theorem 3.1 (Global Optimality Conditions).** For `K ≥ 2` classes, `n ≥ 1`
examples per class, feature dimension `d ≥ K - 1`, `λ_W, λ_H > 0` and `λ_b ≥ 0`: every global
minimizer `(W, H, b)` of the regularised objective satisfies, with `ρ = ∑ₖ ‖w_k‖²`,

* `‖w_k‖² = ρ/K` and `⟪w_k, w_l⟫ = -ρ/(K(K-1))` for `k ≠ l`
  (that is, `W Wᵀ = (ρ/(K-1)) (I - (1/K) 𝟙𝟙ᵀ)`);
* `h_{k,i} = √(λ_W/(λ_H n)) • w_k` and `∑ₖ h_{k,i} = 0`;
* `b` is constant, and `b = 0` or `λ_b = 0`.

Differences from the paper. (1) The paper normalises by the common row norm `w⋆` and asserts
`(1/w⋆²) W Wᵀ = K/(K-1) (I - (1/K) 𝟙𝟙ᵀ)` (for `(1/w⋆) U Wᵀ` with any orthogonal `U`, which has the
same Gram matrix). That is meaningless when `W = 0`, which happens at every global minimizer
exactly when `K² n λ_W λ_H ≥ 1` (`zhu_et_al_nontrivial`). The scale-free identity stated here is item (d) of
the paper's appendix proof; it holds in all cases and gives the paper's form whenever `W ≠ 0`
(second part of `zhu_et_al_nontrivial`). The normalised clause, without any smallness condition
on `λ_W λ_H`, is in both the arXiv version (v1) and the NeurIPS 2021 proceedings version.
(2) The dimension hypothesis `d ≥ K - 1` is that of the NeurIPS 2021 proceedings version; the
arXiv version (v1) assumed `d ≥ K` (`d > K` in its appendix). (3) `λ_b ≥ 0` is allowed; the paper
takes `λ_b > 0`, and then the last clause says `b = 0`. `K ≥ 2` and `n ≥ 1` are implicit in the
paper. -/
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
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hm := (ufm_minimizer_iff lW lH lb W H b).1 hmin
  simpa only [Fintype.card_fin] using
    hm.neuralCollapse (by simpa only [Fintype.card_fin] using hK)
      hlW hlH hlb (main_exists_isSimplexETF hK hd)

/-- The regularised objective of Zhu et al. has a global minimizer. -/
theorem zhu_et_al_exists {K n d : ℕ} (hK : 2 ≤ K) (hn : 1 ≤ n) (hd : K ≤ d + 1)
    {lW lH lb : ℝ} (hlW : 0 < lW) (hlH : 0 < lH) (hlb : 0 ≤ lb) :
    ∃ (W : Fin K → EuclideanSpace ℝ (Fin d)) (H : Fin K → Fin n → EuclideanSpace ℝ (Fin d))
      (b : Fin K → ℝ),
      ∀ (W' : Fin K → EuclideanSpace ℝ (Fin d))
        (H' : Fin K → Fin n → EuclideanSpace ℝ (Fin d)) (b' : Fin K → ℝ),
        ufmObjective lW lH lb W H b ≤ ufmObjective lW lH lb W' H' b' := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨W, H, b, hmin⟩ := exists_isRegMinimizer (κ := Fin n)
    (by simpa only [Fintype.card_fin] using hK) hlW hlH hlb (main_exists_isSimplexETF hK hd)
  exact ⟨W, H, b, (ufm_minimizer_iff lW lH lb W H b).2 hmin⟩

/-- Non-trivial collapse in the regularised model: a global minimizer has `W ≠ 0` exactly when
`K² n λ_W λ_H < 1`, and then the rows of `W`, divided by their common norm, form a simplex
ETF.

This threshold is not in Zhu et al. It is in Hong and Ling, *Neural Collapse for Unconstrained
Feature Model under Cross-entropy Loss with Imbalanced Data* (arXiv:2309.09725v2),
Theorem 3.1(c): for balanced classes the solution is zero when `N λ_Z ≥ √(N/K)`, where
`N = K n` and `λ_Z = √(λ_W λ_H)`, which is `K² n λ_W λ_H ≥ 1`; they assume `d ≥ K` and
`λ_b > 0`. -/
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
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hK' : 2 ≤ Fintype.card (Fin K) := by simpa only [Fintype.card_fin] using hK
  have hETF := main_exists_isSimplexETF hK hd
  have hm := (ufm_minimizer_iff lW lH lb W H b).1 hmin
  constructor
  · simpa only [Fintype.card_fin] using hm.pos_iff hK' hlW hlH hlb hETF
  · intro hW
    simpa only [Fintype.card_fin, one_div] using hm.isSimplexETF hK' hlW hlH hlb hETF hW

end NeuralCollapse

#print axioms NeuralCollapse.fang_he_long_su_theorem_1
#print axioms NeuralCollapse.fang_he_long_su_exists
#print axioms NeuralCollapse.neural_collapse_nc1_nc2_nc3
#print axioms NeuralCollapse.lu_steinerberger_theorem_1
#print axioms NeuralCollapse.zhu_et_al_theorem_3_1
#print axioms NeuralCollapse.zhu_et_al_exists
#print axioms NeuralCollapse.zhu_et_al_nontrivial
#print axioms NeuralCollapse.lu_steinerberger_exists
#print axioms NeuralCollapse.exists_isSimplexETF_fin_iff
