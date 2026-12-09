import Mathlib

/-!
# Simplex equiangular tight frames

A family `M : ι → E` of `K = Fintype.card ι` vectors in a real inner product space is a
*simplex equiangular tight frame* (simplex ETF) when every vector has norm one and any two
distinct vectors have inner product `-1 / (K - 1)`.

Main statements

* `isSimplexETF_iff_gram`: Gram-matrix characterisation
  `Mᵀ M = K/(K-1) • (I - (1/K) 𝟙𝟙ᵀ)`.
* `isSimplexETF_of_orthonormal`, `IsSimplexETF.exists_orthonormal`: equivalence with the matrix
  definition used in the neural-collapse literature (Papyan–Han–Donoho; Fang–He–Long–Su,
  Definition 1): the columns of `√(K/(K-1)) • P (I - (1/K) 𝟙𝟙ᵀ)` with `Pᵀ P = I`.
  The matrix definition needs `dim E ≥ K`. In the boundary dimension `dim E = K - 1` (the footnote
  to Definition 1 of Fang–He–Long–Su) the intrinsic definition used here is the right notion; it is
  equivalent to the Gram identity in every dimension.
* `exists_isSimplexETF_iff`: a simplex ETF of `K ≥ 2` vectors exists in a finite-dimensional
  space `E` if and only if `K ≤ dim E + 1`.
* `IsSimplexETF.sum_eq_zero`, `IsSimplexETF.sum_inner_sq_of_mem_span`: the vectors sum to zero and
  form a tight frame of their span with frame constant `K/(K-1)`.
-/

open scoped InnerProductSpace

namespace NeuralCollapse

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A family `M : ι → E` of `K = Fintype.card ι` vectors is a **simplex equiangular tight frame**
if all vectors have unit norm and any two distinct vectors have inner product `-1/(K-1)`. -/
def IsSimplexETF (M : ι → E) : Prop :=
  (∀ k, ‖M k‖ = 1) ∧ ∀ k l, k ≠ l → ⟪M k, M l⟫_ℝ = -1 / ((Fintype.card ι : ℝ) - 1)

namespace IsSimplexETF

variable {M : ι → E}

theorem norm_eq (hM : IsSimplexETF M) (k : ι) : ‖M k‖ = 1 := hM.1 k

theorem inner_self (hM : IsSimplexETF M) (k : ι) : ⟪M k, M k⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, hM.norm_eq k]
  norm_num

theorem inner_of_ne (hM : IsSimplexETF M) {k l : ι} (h : k ≠ l) :
    ⟪M k, M l⟫_ℝ = -1 / ((Fintype.card ι : ℝ) - 1) := hM.2 k l h

theorem inner_eq [DecidableEq ι] (hM : IsSimplexETF M) (k l : ι) :
    ⟪M k, M l⟫_ℝ = if k = l then 1 else -1 / ((Fintype.card ι : ℝ) - 1) := by
  split_ifs with h
  · subst l
    exact hM.inner_self k
  · exact hM.inner_of_ne h

private theorem inner_eq_sub [DecidableEq ι] (hM : IsSimplexETF M)
    (hK : 2 ≤ Fintype.card ι) (k l : ι) :
    ⟪M k, M l⟫_ℝ = ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) *
      (if k = l then 1 else 0) - 1 / ((Fintype.card ι : ℝ) - 1) := by
  have h : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hK
    linarith
  rw [hM.inner_eq]
  split_ifs <;> field_simp
  ring

/-- The vectors of a simplex ETF (with at least two vectors) sum to zero. -/
theorem sum_eq_zero (hM : IsSimplexETF M) (hK : 2 ≤ Fintype.card ι) : ∑ k, M k = 0 := by
  classical
  have h : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hK
    linarith
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [sum_inner]
  apply Finset.sum_eq_zero
  intro k _
  simp_rw [inner_sum, hM.inner_eq_sub hK, Finset.sum_sub_distrib]
  simp
  field_simp
  ring

/-- The vectors of a simplex ETF (with at least two vectors) are pairwise distinct. -/
theorem injective (hM : IsSimplexETF M) (hK : 2 ≤ Fintype.card ι) : Function.Injective M := by
  intro k l h
  by_contra hkl
  have hi := hM.inner_of_ne hkl
  rw [h, hM.inner_self] at hi
  have hpos : 0 < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hK
    linarith
  have := (div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hpos)
  linarith

/-- The image of a simplex ETF under a linear isometry is a simplex ETF. -/
theorem map_linearIsometry {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (hM : IsSimplexETF M) (f : E →ₗᵢ[ℝ] F) : IsSimplexETF (fun k => f (M k)) := by
  constructor
  · intro k
    simpa using hM.norm_eq k
  · intro k l hkl
    simpa only [f.inner_map_map] using hM.inner_of_ne hkl

/-- Tight-frame property: on the span of a simplex ETF the frame operator is `K/(K-1)` times the
identity, in the quadratic-form version `∑ₖ ⟪x, Mₖ⟫² = K/(K-1) ‖x‖²`. -/
theorem sum_inner_sq_of_mem_span (hM : IsSimplexETF M) (hK : 2 ≤ Fintype.card ι) {x : E}
    (hx : x ∈ Submodule.span ℝ (Set.range M)) :
    ∑ k, ⟪x, M k⟫_ℝ ^ 2 =
      (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) * ‖x‖ ^ 2 := by
  classical
  have hf : ∀ x ∈ Submodule.span ℝ (Set.range M),
      ∑ k, ⟪x, M k⟫_ℝ • M k =
        ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) • x := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, rfl⟩ := hy
      simp_rw [hM.inner_eq_sub hK, sub_smul, mul_smul, ite_smul,
        one_smul, zero_smul, Finset.sum_sub_distrib]
      simp [← Finset.smul_sum, hM.sum_eq_zero hK]
    | zero => simp
    | add y z hy hz ihy ihz =>
      simp_rw [inner_add_left, add_smul, Finset.sum_add_distrib, ihy, ihz, smul_add]
    | smul a y hy ih =>
      simp_rw [real_inner_smul_left, mul_smul, ← Finset.smul_sum, ih]
      exact smul_comm _ _ _
  have hi := congrArg (fun y => ⟪x, y⟫_ℝ) (hf x hx)
  simpa only [inner_sum, real_inner_smul_right, ← pow_two,
    real_inner_self_eq_norm_sq] using hi

/-- A simplex ETF of `K ≥ 2` vectors needs dimension at least `K - 1`. -/
theorem card_le_finrank_add_one [FiniteDimensional ℝ E] (hM : IsSimplexETF M)
    (hK : 2 ≤ Fintype.card ι) : Fintype.card ι ≤ Module.finrank ℝ E + 1 := by
  classical
  have hK' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hK
  have hden : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  have hneg : -1 / ((Fintype.card ι : ℝ) - 1) ≠ 0 :=
    div_ne_zero (by norm_num) hden
  obtain ⟨k₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  have hli : LinearIndependent ℝ (fun k : {k : ι // k ≠ k₀} => M k) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc l
    have hs := congrArg (fun y => ⟪y, M k₀⟫_ℝ) hc
    simp only [sum_inner, real_inner_smul_left, inner_zero_left] at hs
    have hg₀ (j : {k : ι // k ≠ k₀}) := hM.inner_of_ne j.property
    simp_rw [hg₀] at hs
    rw [← Finset.sum_mul] at hs
    have hs0 : ∑ k, c k = 0 := (mul_eq_zero.mp hs).resolve_right hneg
    have hi := congrArg (fun y => ⟪y, M l⟫_ℝ) hc
    simp only [sum_inner, real_inner_smul_left, inner_zero_left] at hi
    have hg (j : {k : ι // k ≠ k₀}) : ⟪M j, M l⟫_ℝ =
        ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) *
          (if j = l then 1 else 0) - 1 / ((Fintype.card ι : ℝ) - 1) := by
      simpa only [Subtype.coe_inj] using hM.inner_eq_sub hK j l
    simp_rw [hg, mul_sub, Finset.sum_sub_distrib] at hi
    simpa [mul_ite, ← Finset.sum_mul, hs0, hden,
      show Fintype.card ι ≠ 0 by omega] using hi
  have hd := hli.fintype_card_le_finrank
  have hc : Fintype.card {k : ι // k ≠ k₀} = Fintype.card ι - 1 := by
    simp
  rw [hc] at hd
  omega

private theorem finrank_span_lt {M : ι → E} (hM : IsSimplexETF M) (hK : 2 ≤ Fintype.card ι) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range M)) < Fintype.card ι := by
  classical
  obtain ⟨k₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  by_contra h
  have hli : LinearIndependent ℝ M :=
    linearIndependent_iff_card_le_finrank_span.mpr (Nat.le_of_not_gt h)
  have hc := Fintype.linearIndependent_iff.mp hli (fun _ => (1 : ℝ))
    (by simpa using hM.sum_eq_zero hK) k₀
  norm_num at hc

end IsSimplexETF

/-- **Gram-matrix characterisation** of a simplex ETF with `K ≥ 2` vectors:
`Mᵀ M = K/(K-1) • (I - (1/K) 𝟙𝟙ᵀ)`. -/
theorem isSimplexETF_iff_gram [DecidableEq ι] (hK : 2 ≤ Fintype.card ι) (M : ι → E) :
    IsSimplexETF M ↔
      Matrix.gram ℝ M =
        ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) •
          ((1 : Matrix ι ι ℝ) - (1 / (Fintype.card ι : ℝ)) • Matrix.of fun _ _ => (1 : ℝ)) := by
  have hK' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hK
  have hden : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  have hentry (k l : ι) :
      (((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) •
        ((1 : Matrix ι ι ℝ) - (1 / (Fintype.card ι : ℝ)) •
          Matrix.of fun _ _ => (1 : ℝ)) : Matrix ι ι ℝ) k l =
        if k = l then 1 else -1 / ((Fintype.card ι : ℝ) - 1) := by
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul]
    split_ifs <;> field_simp
    ring
  constructor
  · intro hM
    ext k l
    rw [Matrix.gram_apply, hentry, hM.inner_eq]
  · intro h
    have hi (k l : ι) := congrFun (congrFun h k) l
    simp only [Matrix.gram_apply, hentry] at hi
    constructor
    · intro k
      rw [norm_eq_sqrt_real_inner, hi]
      simp
    · intro k l hkl
      simpa [hkl] using hi k l

/-- The matrix definition of the literature gives a simplex ETF: if `P` has orthonormal columns
then the columns of `√(K/(K-1)) • P (I - (1/K) 𝟙𝟙ᵀ)`, that is the vectors
`√(K/(K-1)) • (Pₖ - (1/K) ∑ⱼ Pⱼ)`, form a simplex ETF. -/
theorem isSimplexETF_of_orthonormal (hK : 2 ≤ Fintype.card ι) {P : ι → E}
    (hP : Orthonormal ℝ P) :
    IsSimplexETF fun k =>
      Real.sqrt ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) •
        (P k - (1 / (Fintype.card ι : ℝ)) • ∑ j, P j) := by
  classical
  have hK' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hK
  have hden : 0 < (Fintype.card ι : ℝ) - 1 := by linarith
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  apply (isSimplexETF_iff_gram hK _).mpr
  ext k l
  simp only [Matrix.gram_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← pow_two,
    Real.sq_sqrt (le_of_lt (div_pos (by linarith) hden))]
  congr 1
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, inner_sum, sum_inner, orthonormal_iff_ite.mp hP]
  simp
  field_simp
  ring

/-- Conversely, when the ambient dimension is at least `K`, every simplex ETF arises from the
matrix definition of the literature. -/
theorem IsSimplexETF.exists_orthonormal [FiniteDimensional ℝ E] {M : ι → E}
    (hM : IsSimplexETF M) (hK : 2 ≤ Fintype.card ι)
    (hd : Fintype.card ι ≤ Module.finrank ℝ E) :
    ∃ P : ι → E, Orthonormal ℝ P ∧ ∀ k,
      M k = Real.sqrt ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) •
        (P k - (1 / (Fintype.card ι : ℝ)) • ∑ j, P j) := by
  classical
  have hK' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hK
  have hden : 0 < (Fintype.card ι : ℝ) - 1 := by linarith
  have hcard : 0 < (Fintype.card ι : ℝ) := by linarith
  let S := Submodule.span ℝ (Set.range M)
  have hS : S ≠ ⊤ := ne_of_lt (Submodule.lt_top_of_finrank_lt_finrank
    (lt_of_lt_of_le (hM.finrank_span_lt hK) hd))
  have hperp : Sᗮ ≠ ⊥ := by
    intro h
    exact hS ((Submodule.orthogonal_eq_bot_iff (K := S)).mp h)
  obtain ⟨q, hq, hq₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hperp
  let u : E := ‖q‖⁻¹ • q
  have hu : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hq₀
  have hMu (k : ι) : ⟪M k, u⟫_ℝ = 0 := by
    have h := (S.mem_orthogonal q).mp hq (M k)
      (Submodule.subset_span (Set.mem_range_self k))
    simp only [u, real_inner_smul_right, h, mul_zero]
  have huM (k : ι) : ⟪u, M k⟫_ℝ = 0 := by rw [real_inner_comm, hMu]
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  let a := Real.sqrt ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1))
  let b := Real.sqrt (1 / (Fintype.card ι : ℝ))
  have ha : a ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (div_pos hcard hden))
  have haa : a ^ 2 = (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) :=
    Real.sq_sqrt (le_of_lt (div_pos hcard hden))
  have hai : a⁻¹ * a⁻¹ = ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ) := by
    rw [← pow_two, inv_pow, haa, inv_div]
  have hbb : b * b = 1 / (Fintype.card ι : ℝ) := by
    rw [← pow_two]
    exact Real.sq_sqrt (le_of_lt (one_div_pos.mpr hcard))
  let P : ι → E := fun k => a⁻¹ • M k + b • u
  have hP : Orthonormal ℝ P := by
    rw [orthonormal_iff_ite]
    intro k l
    simp only [P, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hMu, huM, huu, mul_zero, add_zero,
      zero_add, mul_one, hM.inner_eq]
    rw [← mul_assoc, hai, hbb]
    split_ifs <;> field_simp <;> ring
  have hmean : (1 / (Fintype.card ι : ℝ)) • ∑ j, P j = b • u := by
    simp only [P, Finset.sum_add_distrib, ← Finset.smul_sum, hM.sum_eq_zero hK,
      smul_zero, zero_add, Finset.sum_const, Finset.card_univ]
    simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp
  refine ⟨P, hP, fun k => ?_⟩
  rw [hmean]
  change M k = a • (a⁻¹ • M k + b • u - b • u)
  rw [add_sub_cancel_right, smul_smul, mul_inv_cancel₀ ha, one_smul]

private theorem simplex_isometry_of_finrank_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (h : Module.finrank ℝ E ≤ Module.finrank ℝ F) : Nonempty (E →ₗᵢ[ℝ] F) := by
  let b := stdOrthonormalBasis ℝ E
  let c := stdOrthonormalBasis ℝ F
  let j : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ F) := Fin.castLE h
  let f : E →ₗ[ℝ] F := b.toBasis.constr ℝ (fun i => c (j i))
  refine ⟨f.isometryOfOrthonormal (v := b.toBasis) b.orthonormal ?_⟩
  have hf : f ∘ b.toBasis = c ∘ j := by
    funext i
    exact b.toBasis.constr_basis ℝ _ i
  rw [hf]
  exact c.orthonormal.comp j (Fin.castLE_injective h)

/-- **Existence.** A simplex ETF of `K ≥ 2` vectors exists as soon as `K ≤ dim E + 1`. -/
theorem exists_isSimplexETF [FiniteDimensional ℝ E] (hK : 2 ≤ Fintype.card ι)
    (hd : Fintype.card ι ≤ Module.finrank ℝ E + 1) : ∃ M : ι → E, IsSimplexETF M := by
  classical
  let P : ι → EuclideanSpace ℝ ι := fun k => EuclideanSpace.single k 1
  let M : ι → EuclideanSpace ℝ ι := fun k =>
    Real.sqrt ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) •
      (P k - (1 / (Fintype.card ι : ℝ)) • ∑ j, P j)
  have hM : IsSimplexETF M :=
    isSimplexETF_of_orthonormal hK EuclideanSpace.orthonormal_single
  let S := Submodule.span ℝ (Set.range M)
  have hdim : Module.finrank ℝ S ≤ Module.finrank ℝ E := by
    have := hM.finrank_span_lt hK
    dsimp [S]
    omega
  obtain ⟨f⟩ := simplex_isometry_of_finrank_le hdim
  let N : ι → S := fun k => ⟨M k, Submodule.subset_span (Set.mem_range_self k)⟩
  have hN : IsSimplexETF N := by
    constructor
    · intro k
      exact hM.norm_eq k
    · intro k l hkl
      exact hM.inner_of_ne hkl
  exact ⟨fun k => f (N k), hN.map_linearIsometry f⟩

/-- A simplex ETF of `K ≥ 2` vectors exists in `E` if and only if `K ≤ dim E + 1`. -/
theorem exists_isSimplexETF_iff [FiniteDimensional ℝ E] (hK : 2 ≤ Fintype.card ι) :
    (∃ M : ι → E, IsSimplexETF M) ↔ Fintype.card ι ≤ Module.finrank ℝ E + 1 :=
  ⟨fun ⟨_, hM⟩ => hM.card_le_finrank_add_one hK, exists_isSimplexETF hK⟩

end NeuralCollapse
