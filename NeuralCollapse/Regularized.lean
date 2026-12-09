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

The proof reduces to the layer-peeled model: a global minimizer of `f` attains the
layer-peeled lower bound for its own energies
`E_W = ‖W‖_F²/K`, `E_H = ‖H‖_F²/(K n)`, because the neural-collapse configuration with these
energies and zero bias is a competitor with the same regulariser; the balance
`λ_W ‖W‖_F² = λ_H ‖H‖_F²` follows by differentiating the scalar rescaling
`(t W, H / t)` at `t = 1`. The sharp threshold follows from the derivative of `regValue`
along the balanced ray, including its right-hand derivative at zero.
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

omit [DecidableEq ι] [InnerProductSpace ℝ E] in
private lemma reg_feasible (W : ι → E) (H : ι → κ → E) :
    Feasible ((∑ k, ‖W k‖ ^ 2) / (Fintype.card ι : ℝ))
      ((∑ k, ∑ i, ‖H k i‖ ^ 2) / ((Fintype.card ι : ℝ) * Fintype.card κ)) W H := by
  constructor
  · exact le_rfl
  · simp only [← Finset.sum_div, div_div]
    rw [mul_comm]

/-- Lower bound: `f(W, H, b) ≥ regValue (‖W‖_F², ‖H‖_F²) + (λ_b/2) ‖b‖²`. -/
theorem regValue_le_regObj (hK : 2 ≤ Fintype.card ι) [Nonempty κ] (lW lH lb : ℝ)
    (W : ι → E) (H : ι → κ → E) (b : ι → ℝ) :
    regValue (Fintype.card ι) (Fintype.card κ) lW lH
        (∑ k, ‖W k‖ ^ 2) (∑ k, ∑ i, ‖H k i‖ ^ 2) + lb / 2 * ∑ k, b k ^ 2 ≤
      regObj lW lH lb W H b := by
  have h := minRisk_le_risk hK (by positivity) (by positivity) (reg_feasible W H) b
  unfold regValue regObj
  linarith

private lemma reg_competitor (hK : 2 ≤ Fintype.card ι) [Nonempty κ]
    {M : ι → E} (hM : IsSimplexETF M) {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (lW lH lb : ℝ) :
    regObj lW lH lb
      (fun k => Real.sqrt (a / (Fintype.card ι : ℝ)) • M k)
      (fun k (_ : κ) => Real.sqrt (h / ((Fintype.card ι : ℝ) * Fintype.card κ)) • M k)
      0 = regValue (Fintype.card ι) (Fintype.card κ) lW lH a h := by
  have hKp : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hnp : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hWa : ∑ k, ‖Real.sqrt (a / (Fintype.card ι : ℝ)) • M k‖ ^ 2 = a := by
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      hM.norm_eq, mul_one, Real.sq_sqrt (div_nonneg ha hKp.le), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hHh : ∑ k, ∑ _ : κ,
      ‖Real.sqrt (h / ((Fintype.card ι : ℝ) * Fintype.card κ)) • M k‖ ^ 2 = h := by
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      hM.norm_eq, mul_one, Real.sq_sqrt (div_nonneg hh (mul_pos hKp hnp).le),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hc : IsCollapsed (a / (Fintype.card ι : ℝ))
      (h / ((Fintype.card ι : ℝ) * Fintype.card κ))
      (fun k => Real.sqrt (a / (Fintype.card ι : ℝ)) • M k)
      (fun k (_ : κ) => Real.sqrt (h / ((Fintype.card ι : ℝ) * Fintype.card κ)) • M k) :=
    ⟨M, hM, fun _ => rfl, fun _ _ => rfl⟩
  unfold regObj regValue
  rw [show (0 : ι → ℝ) = (fun _ => 0) from rfl,
    hc.risk_eq hK (by positivity) 0, hWa, hHh]
  simp

private lemma reg_min_value (hmin : IsRegMinimizer lW lH lb W H b)
    (hK : 2 ≤ Fintype.card ι) [Nonempty κ] (hlb : 0 ≤ lb)
    (hETF : ∃ M : ι → E, IsSimplexETF M) :
    regObj lW lH lb W H b =
        regValue (Fintype.card ι) (Fintype.card κ) lW lH
          (∑ k, ‖W k‖ ^ 2) (∑ k, ∑ i, ‖H k i‖ ^ 2) ∧
      ∀ a h : ℝ, 0 ≤ a → 0 ≤ h →
        regValue (Fintype.card ι) (Fintype.card κ) lW lH
            (∑ k, ‖W k‖ ^ 2) (∑ k, ∑ i, ‖H k i‖ ^ 2) ≤
          regValue (Fintype.card ι) (Fintype.card κ) lW lH a h := by
  obtain ⟨M, hM⟩ := hETF
  have hcomp : ∀ a h, 0 ≤ a → 0 ≤ h → regObj lW lH lb W H b ≤
      regValue (Fintype.card ι) (Fintype.card κ) lW lH a h := by
    intro a h ha hh
    rw [← reg_competitor hK hM ha hh lW lH lb]
    exact hmin _ _ _
  have hlo := regValue_le_regObj hK lW lH lb W H b
  have hb : 0 ≤ lb / 2 * ∑ k, b k ^ 2 := by positivity
  have heq := le_antisymm (hcomp (∑ k, ‖W k‖ ^ 2) (∑ k, ∑ i, ‖H k i‖ ^ 2) (by positivity) (by positivity)) (by linarith)
  exact ⟨heq, fun a h ha hh => heq ▸ hcomp a h ha hh⟩

private lemma reg_min_risk (hmin : IsRegMinimizer lW lH lb W H b)
    (hK : 2 ≤ Fintype.card ι) [Nonempty κ] (hlb : 0 ≤ lb)
    (hETF : ∃ M : ι → E, IsSimplexETF M) :
    risk W H b = minRisk (Fintype.card ι)
      ((∑ k, ‖W k‖ ^ 2) / (Fintype.card ι : ℝ))
      ((∑ k, ∑ i, ‖H k i‖ ^ 2) / ((Fintype.card ι : ℝ) * Fintype.card κ)) ∧
      lb * ∑ k, b k ^ 2 = 0 := by
  have heq := (reg_min_value hmin hK hlb hETF).1
  have hlo := minRisk_le_risk hK (by positivity) (by positivity) (reg_feasible W H) b
  have hb : 0 ≤ lb / 2 * ∑ k, b k ^ 2 := by positivity
  unfold regObj regValue at heq
  constructor <;> nlinarith

omit [DecidableEq ι] in
private lemma reg_risk_scale (t : ℝ) (ht : t ≠ 0) (W : ι → E)
    (H : ι → κ → E) (b : ι → ℝ) :
    risk (fun k => t • W k) (fun k i => t⁻¹ • H k i) b = risk W H b := by
  unfold risk logits
  simp only [real_inner_smul_left, real_inner_smul_right]
  simp [ht]

private lemma reg_norm_scale (t : ℝ) (x : E) : ‖t • x‖ ^ 2 = t ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

omit [DecidableEq ι] in
/-- Balance of a global minimizer: `λ_W ‖W‖_F² = λ_H ‖H‖_F²`. -/
theorem IsRegMinimizer.balance (hmin : IsRegMinimizer lW lH lb W H b) :
    lW * ∑ k, ‖W k‖ ^ 2 = lH * ∑ k, ∑ i, ‖H k i‖ ^ 2 := by
  let a := ∑ k, ‖W k‖ ^ 2
  let h := ∑ k, ∑ i, ‖H k i‖ ^ 2
  let f : ℝ → ℝ := fun t => lW / 2 * (t ^ 2 * a) + lH / 2 * ((t⁻¹) ^ 2 * h)
  have hf : IsMinOn f (Set.Ioi 0) 1 := by
    intro t ht
    have hi := hmin (fun k => t • W k) (fun k i => t⁻¹ • H k i) b
    unfold regObj at hi
    rw [reg_risk_scale t (ne_of_gt ht)] at hi
    simp only [reg_norm_scale, ← Finset.mul_sum] at hi
    dsimp [f, a, h]
    simp only [one_pow, inv_one, one_mul]
    linarith
  have hd : HasDerivAt f (lW * a - lH * h) 1 := by
    convert ((((hasDerivAt_id (1 : ℝ)).pow 2).mul_const a).const_mul (lW / 2)).add
      (((((hasDerivAt_id (1 : ℝ)).inv (by norm_num)).pow 2).mul_const h).const_mul
        (lH / 2)) using 1
    norm_num [f]
    ring
  have hz := (hf.isLocalMin (isOpen_Ioi.mem_nhds (by norm_num))).hasDerivAt_eq_zero hd
  dsimp [a, h] at hz
  linarith

omit [InnerProductSpace ℝ E] in
private lemma reg_zero_of_sum_norm_sq {α : Type*} [Fintype α] (v : α → E)
    (hv : ∑ j, ‖v j‖ ^ 2 = 0) : ∀ j, v j = 0 := by
  intro j
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖v j‖)).mp hv j
    (Finset.mem_univ j)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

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
  let a := ∑ k, ‖W k‖ ^ 2
  let h := ∑ k, ∑ i, ‖H k i‖ ^ 2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hKp : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hnp : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hbal : lW * a = lH * h := hmin.balance
  obtain ⟨hr, hb⟩ := reg_min_risk hmin hK hlb hETF
  have hbc := bias_const_of_risk_eq hK (by positivity) (by positivity) (reg_feasible W H) hr
  have hc : IsCollapsed (a / (Fintype.card ι : ℝ))
      (h / ((Fintype.card ι : ℝ) * Fintype.card κ)) W H := by
    by_cases hap : 0 < a
    · have hhp : 0 < h := by nlinarith
      exact (isCollapsed_of_risk_eq hK (by positivity) (by positivity)
        (reg_feasible W H) hr).1
    · have haz : a = 0 := by linarith
      have hhz : h = 0 := by nlinarith
      have hWz := reg_zero_of_sum_norm_sq W haz
      have hHz : ∀ k i, H k i = 0 := by
        intro k
        apply reg_zero_of_sum_norm_sq
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by positivity)).mp hhz k
          (Finset.mem_univ k)
      obtain ⟨M, hM⟩ := hETF
      exact ⟨M, hM, by simpa [haz] using hWz, by simpa [hhz] using hHz⟩
  have hfeat : ∀ k i, H k i = Real.sqrt (lW / (lH * (Fintype.card κ : ℝ))) • W k := by
    by_cases hap : 0 < a
    · have he : h / ((Fintype.card ι : ℝ) * Fintype.card κ) /
          (a / (Fintype.card ι : ℝ)) = lW / (lH * (Fintype.card κ : ℝ)) := by
        field_simp
        nlinarith
      intro k i
      rw [hc.feature_eq_smul_classifier (by positivity) (by positivity) k i, he]
    · have haz : a = 0 := by linarith
      have hhz : h = 0 := by nlinarith
      have hWz := reg_zero_of_sum_norm_sq W haz
      obtain ⟨M, hM, hW, hH⟩ := hc
      intro k i
      simp [hH, hhz, hWz]
  obtain ⟨M, hM, hW, hH⟩ := hc
  refine ⟨?_, ?_, hfeat, ?_, ?_⟩
  · intro k
    rw [hW k, norm_smul, hM.norm_eq, mul_one, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt (by positivity)]
  · intro k l hkl
    rw [hW k, hW l, real_inner_smul_left, real_inner_smul_right, hM.inner_of_ne hkl]
    rw [← mul_assoc, ← pow_two, Real.sq_sqrt (by positivity)]
    dsimp [a]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · intro i
    simp only [hH, ← Finset.smul_sum, hM.sum_eq_zero hK, smul_zero]
  · haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    let k₀ : ι := Classical.choice inferInstance
    refine ⟨b k₀, fun k => hbc k k₀, ?_⟩
    by_cases hlbz : lb = 0
    · exact Or.inr hlbz
    · left
      have hsum : ∑ k, b k ^ 2 = 0 := (mul_eq_zero.mp hb).resolve_left hlbz
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => sq_nonneg (b k))).mp hsum k₀ (Finset.mem_univ k₀))

/-- Gram-matrix form of item 1 of `IsRegMinimizer.neuralCollapse`:
`W Wᵀ = (ρ/(K-1)) (I - (1/K) 𝟙𝟙ᵀ)` with `ρ = ∑ₖ ‖W k‖²`. -/
theorem IsRegMinimizer.gram_eq (hmin : IsRegMinimizer lW lH lb W H b)
    (hK : 2 ≤ Fintype.card ι) [Nonempty κ] (hlW : 0 < lW) (hlH : 0 < lH) (hlb : 0 ≤ lb)
    (hETF : ∃ M : ι → E, IsSimplexETF M) :
    Matrix.gram ℝ W =
      ((∑ k, ‖W k‖ ^ 2) / ((Fintype.card ι : ℝ) - 1)) •
        ((1 : Matrix ι ι ℝ) - (1 / (Fintype.card ι : ℝ)) • Matrix.of fun _ _ => (1 : ℝ)) := by
  obtain ⟨hn, hi, _⟩ := hmin.neuralCollapse hK hlW hlH hlb hETF
  have hKp : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hKm : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hK
    linarith
  ext k l
  by_cases hkl : k = l
  · subst l
    rw [Matrix.gram_apply, real_inner_self_eq_norm_sq, hn k]
    simp only [Matrix.smul_apply,
      Matrix.sub_apply, Matrix.one_apply_eq, Matrix.of_apply, smul_eq_mul, mul_one]
    field_simp
  · simp only [Matrix.gram_apply, hi k l hkl, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply_ne hkl, Matrix.of_apply, smul_eq_mul, mul_one, zero_sub]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

/-- At a global minimizer with `W ≠ 0`, the normalised classifier rows form a simplex ETF. -/
theorem IsRegMinimizer.isSimplexETF (hmin : IsRegMinimizer lW lH lb W H b)
    (hK : 2 ≤ Fintype.card ι) [Nonempty κ] (hlW : 0 < lW) (hlH : 0 < lH) (hlb : 0 ≤ lb)
    (hETF : ∃ M : ι → E, IsSimplexETF M) (hW : 0 < ∑ k, ‖W k‖ ^ 2) :
    IsSimplexETF fun k =>
      (Real.sqrt ((∑ l, ‖W l‖ ^ 2) / (Fintype.card ι : ℝ)))⁻¹ • W k := by
  have hKp : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hnp : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hbal := hmin.balance
  have hH : 0 < ∑ k, ∑ i, ‖H k i‖ ^ 2 := by nlinarith
  have hr := (reg_min_risk hmin hK hlb hETF).1
  obtain ⟨⟨M, hM, hWM, _⟩, _⟩ := isCollapsed_of_risk_eq hK (by positivity)
    (by positivity) (reg_feasible W H) hr
  have hs : Real.sqrt ((∑ k, ‖W k‖ ^ 2) / (Fintype.card ι : ℝ)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (by positivity))
  have heq : (fun k => (Real.sqrt ((∑ l, ‖W l‖ ^ 2) / (Fintype.card ι : ℝ)))⁻¹ • W k) = M := by
    funext k
    rw [hWM k, smul_smul, inv_mul_cancel₀ hs, one_smul]
  rw [heq]
  exact hM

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
  exact reg_min_value hmin hK hlb hETF

private lemma reg_value_continuous {K n : ℕ} (hK : 2 ≤ K) (lW lH : ℝ) :
    Continuous (fun p : ℝ × ℝ => regValue K n lW lH p.1 p.2) := by
  have hKm : (0 : ℝ) ≤ K - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  unfold regValue minRisk ceFloor
  fun_prop (disch := (intro x; positivity))

private lemma reg_value_zero (K n : ℕ) (lW lH : ℝ) :
    regValue K n lW lH 0 0 = Real.log K := by
  simp [regValue, minRisk, ceFloor_zero]

private lemma reg_value_ge {K n : ℕ} (hK : 2 ≤ K) (lW lH a h : ℝ) :
    lW / 2 * a + lH / 2 * h ≤ regValue K n lW lH a h := by
  have hn := ceFloor_nonneg (by omega : 1 ≤ K)
    ((K : ℝ) / ((K : ℝ) - 1) * Real.sqrt ((a / K) * (h / (K * n))))
  unfold regValue minRisk
  linarith

private lemma reg_value_attains {K n : ℕ} (hK : 2 ≤ K) (hlW : 0 < lW) (hlH : 0 < lH) :
    ∃ a h : ℝ, 0 ≤ a ∧ 0 ≤ h ∧ ∀ a' h' : ℝ, 0 ≤ a' → 0 ≤ h' →
      regValue K n lW lH a h ≤ regValue K n lW lH a' h' := by
  let A := 2 * Real.log K / lW
  let B := 2 * Real.log K / lH
  have hlog : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let S : Set (ℝ × ℝ) := Set.Icc 0 A ×ˢ Set.Icc 0 B
  have hzero : (0, 0) ∈ S := ⟨⟨le_rfl, hA⟩, ⟨le_rfl, hB⟩⟩
  obtain ⟨p, hp, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    (s := S) ⟨(0, 0), hzero⟩ (reg_value_continuous (n := n) hK lW lH).continuousOn
  refine ⟨p.1, p.2, hp.1.1, hp.2.1, ?_⟩
  intro a h ha hh
  have h0 : regValue K n lW lH p.1 p.2 ≤ regValue K n lW lH 0 0 := hmin hzero
  rw [reg_value_zero] at h0
  have hlo := reg_value_ge (n := n) hK lW lH a h
  have hwa : 0 ≤ lW / 2 * a := by positivity
  have hhh : 0 ≤ lH / 2 * h := by positivity
  by_cases haA : a ≤ A
  · by_cases hhB : h ≤ B
    · exact hmin (show (a, h) ∈ S from ⟨⟨ha, haA⟩, ⟨hh, hhB⟩⟩)
    · have hlt := (div_lt_iff₀ hlH).mp (lt_of_not_ge hhB)
      nlinarith
  · have hlt := (div_lt_iff₀ hlW).mp (lt_of_not_ge haA)
    nlinarith

/-- **Non-vacuity.** The regularised objective has a global minimizer (for `λ_W, λ_H > 0`,
`λ_b ≥ 0`), provided a simplex ETF of `K` vectors exists in `E`. -/
theorem exists_isRegMinimizer (hK : 2 ≤ Fintype.card ι) [Nonempty κ] (hlW : 0 < lW)
    (hlH : 0 < lH) (hlb : 0 ≤ lb) (hETF : ∃ M : ι → E, IsSimplexETF M) :
    ∃ (W : ι → E) (H : ι → κ → E) (b : ι → ℝ), IsRegMinimizer lW lH lb W H b := by
  obtain ⟨a, h, ha, hh, hval⟩ := reg_value_attains (n := Fintype.card κ) hK hlW hlH
  obtain ⟨M, hM⟩ := hETF
  refine ⟨(fun k => Real.sqrt (a / (Fintype.card ι : ℝ)) • M k),
    (fun k _ => Real.sqrt (h / ((Fintype.card ι : ℝ) * Fintype.card κ)) • M k), 0, ?_⟩
  intro W' H' b'
  rw [reg_competitor hK hM ha hh]
  have hlo := regValue_le_regObj hK lW lH lb W' H' b'
  have hv := hval (∑ k, ‖W' k‖ ^ 2) (∑ k, ∑ i, ‖H' k i‖ ^ 2) (by positivity) (by positivity)
  have hb : 0 ≤ lb / 2 * ∑ k, b' k ^ 2 := by positivity
  linarith

private lemma reg_balanced_value {K n : ℕ} (hK : 2 ≤ K) (hn : 0 < n)
    {lW lH a : ℝ} (hlW : 0 < lW) (hlH : 0 < lH) (ha : 0 ≤ a) :
    regValue K n lW lH a (lW * a / lH) =
      ceFloor K (a * (Real.sqrt (lW / (lH * (n : ℝ))) / ((K : ℝ) - 1))) + lW * a := by
  have hKp : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : Real.sqrt ((a / K) * (lW * a / lH / ((K : ℝ) * n))) =
      a / K * Real.sqrt (lW / (lH * (n : ℝ))) := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  unfold regValue minRisk
  rw [hs]
  have he : (K : ℝ) / ((K : ℝ) - 1) * (a / K * Real.sqrt (lW / (lH * (n : ℝ)))) =
      a * (Real.sqrt (lW / (lH * (n : ℝ))) / ((K : ℝ) - 1)) := by
    field_simp
  rw [he]
  field_simp
  ring

private lemma reg_ray_deriv {K : ℕ} (hK : 2 ≤ K) (c lW a : ℝ) :
    HasDerivAt (fun x => ceFloor K (x * c) + lW * x)
      (lW - ceSlope K (a * c) * c) a := by
  have hKm : (0 : ℝ) < K - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hd := (((((hasDerivAt_id a).mul_const c).neg.exp).const_mul ((K : ℝ) - 1)).const_add 1).log
    (by positivity)
  convert hd.add ((hasDerivAt_id a).const_mul lW) using 1
  dsimp [ceFloor, ceSlope]
  ring

private lemma reg_right_deriv_nonneg {f : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivAt f d 0) (hmin : ∀ x, 0 ≤ x → f 0 ≤ f x) : 0 ≤ d := by
  apply ge_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [zero_add, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt ht)) (sub_nonneg.mpr (hmin t (le_of_lt ht)))

private lemma reg_slope_lt {K : ℕ} (hK : 2 ≤ K) {x : ℝ} (hx : 0 < x) :
    ceSlope K x < ((K : ℝ) - 1) / K := by
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hKm : (0 : ℝ) < K - 1 := by linarith
  have hKp : (0 : ℝ) < K := by linarith
  have he : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  unfold ceSlope
  rw [div_lt_div_iff₀ (by positivity) hKp]
  nlinarith [mul_lt_mul_of_pos_left he hKm]

private lemma reg_threshold {K n : ℕ} (hK : 2 ≤ K) (hn : 0 < n)
    {lW lH : ℝ} (hlW : 0 < lW) (hlH : 0 < lH) :
    lW < Real.sqrt (lW / (lH * (n : ℝ))) / K ↔ (K : ℝ) ^ 2 * n * lW * lH < 1 := by
  have hKp : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [lt_div_iff₀ hKp, Real.lt_sqrt (by positivity), lt_div_iff₀ (by positivity)]
  have he : (lW * (K : ℝ)) ^ 2 * (lH * (n : ℝ)) = lW * ((K : ℝ) ^ 2 * n * lW * lH) := by ring
  rw [he]
  simpa only [mul_one] using (mul_lt_mul_iff_right₀ hlW :
    lW * ((K : ℝ) ^ 2 * n * lW * lH) < lW * 1 ↔ (K : ℝ) ^ 2 * n * lW * lH < 1)

/-- **Sharp threshold for non-trivial collapse** (not in Zhu et al.; the same threshold is in
Hong and Ling, arXiv:2309.09725, Theorem 3.1(c)). A global minimizer has `W ≠ 0` if and only if
`K² n λ_W λ_H < 1`. Otherwise `W = 0`, and then `H = 0` follows from
`IsRegMinimizer.balance`. -/
theorem IsRegMinimizer.pos_iff (hmin : IsRegMinimizer lW lH lb W H b)
    (hK : 2 ≤ Fintype.card ι) [Nonempty κ] (hlW : 0 < lW) (hlH : 0 < lH) (hlb : 0 ≤ lb)
    (hETF : ∃ M : ι → E, IsSimplexETF M) :
    0 < ∑ k, ‖W k‖ ^ 2 ↔
      (Fintype.card ι : ℝ) ^ 2 * (Fintype.card κ : ℝ) * lW * lH < 1 := by
  let a := ∑ k, ‖W k‖ ^ 2
  let h := ∑ k, ∑ i, ‖H k i‖ ^ 2
  let g := Real.sqrt (lW / (lH * (Fintype.card κ : ℝ)))
  let c := g / ((Fintype.card ι : ℝ) - 1)
  let f : ℝ → ℝ := fun x => ceFloor (Fintype.card ι) (x * c) + lW * x
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hn : 0 < Fintype.card κ := Fintype.card_pos
  have hnp : (0 : ℝ) < Fintype.card κ := by exact_mod_cast hn
  have hKr : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hK
  have hKp : (0 : ℝ) < Fintype.card ι := by linarith
  have hKm : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by linarith
  have hg : 0 < g := by dsimp [g]; positivity
  have hc : 0 < c := div_pos hg hKm
  have hbal : lW * a = lH * h := hmin.balance
  have hheq : h = lW * a / lH := by apply (eq_div_iff hlH.ne').2; nlinarith
  have hv := (reg_min_value hmin hK hlb hETF).2
  have hray : ∀ x, 0 ≤ x → regValue (Fintype.card ι) (Fintype.card κ)
      lW lH x (lW * x / lH) = f x := by
    intro x hx
    exact reg_balanced_value hK hn hlW hlH hx
  have hf : ∀ x, 0 ≤ x → f a ≤ f x := by
    intro x hx
    rw [← hray a ha, ← hray x hx, ← hheq]
    exact hv x (lW * x / lH) hx (by positivity)
  have hderiv : ∀ x, HasDerivAt f (lW - ceSlope (Fintype.card ι) (x * c) * c) x :=
    reg_ray_deriv hK c lW
  have hs0 : ceSlope (Fintype.card ι) 0 * c = g / (Fintype.card ι : ℝ) := by
    dsimp [ceSlope, c]
    simp only [neg_zero, Real.exp_zero, mul_one]
    field_simp
    ring
  have hthreshold : lW < g / (Fintype.card ι : ℝ) ↔
      (Fintype.card ι : ℝ) ^ 2 * (Fintype.card κ : ℝ) * lW * lH < 1 :=
    reg_threshold hK hn hlW hlH
  constructor
  · intro hap
    have hlocal : IsLocalMin f a :=
      (show IsMinOn f (Set.Ioi 0) a from fun x hx => hf x hx.le).isLocalMin
        (isOpen_Ioi.mem_nhds hap)
    have hz := hlocal.hasDerivAt_eq_zero (hderiv a)
    have hs := mul_lt_mul_of_pos_right (reg_slope_lt hK (mul_pos hap hc)) hc
    have he : (((Fintype.card ι : ℝ) - 1) / Fintype.card ι) * c =
        g / (Fintype.card ι : ℝ) := by
      dsimp [c]
      field_simp
    rw [he] at hs
    exact hthreshold.mp (by linarith)
  · intro ht
    have hlt := hthreshold.mpr ht
    by_contra hnot
    have haz : a = 0 := by dsimp [a] at *; linarith
    have hm0 : ∀ x, 0 ≤ x → f 0 ≤ f x := by simpa [haz] using hf
    have hd0 := hderiv 0
    simp only [zero_mul, hs0] at hd0
    have hdnonneg := reg_right_deriv_nonneg hd0 hm0
    linarith

end NeuralCollapse
