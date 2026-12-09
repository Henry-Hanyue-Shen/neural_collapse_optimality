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
  sorry

theorem inner_of_ne (hM : IsSimplexETF M) {k l : ι} (h : k ≠ l) :
    ⟪M k, M l⟫_ℝ = -1 / ((Fintype.card ι : ℝ) - 1) := hM.2 k l h

theorem inner_eq [DecidableEq ι] (hM : IsSimplexETF M) (k l : ι) :
    ⟪M k, M l⟫_ℝ = if k = l then 1 else -1 / ((Fintype.card ι : ℝ) - 1) := by
  sorry

/-- The vectors of a simplex ETF (with at least two vectors) sum to zero. -/
theorem sum_eq_zero (hM : IsSimplexETF M) (hK : 2 ≤ Fintype.card ι) : ∑ k, M k = 0 := by
  sorry

/-- The vectors of a simplex ETF (with at least two vectors) are pairwise distinct. -/
theorem injective (hM : IsSimplexETF M) (hK : 2 ≤ Fintype.card ι) : Function.Injective M := by
  sorry

/-- The image of a simplex ETF under a linear isometry is a simplex ETF. -/
theorem map_linearIsometry {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (hM : IsSimplexETF M) (f : E →ₗᵢ[ℝ] F) : IsSimplexETF (fun k => f (M k)) := by
  sorry

/-- Tight-frame property: on the span of a simplex ETF the frame operator is `K/(K-1)` times the
identity, in the quadratic-form version `∑ₖ ⟪x, Mₖ⟫² = K/(K-1) ‖x‖²`. -/
theorem sum_inner_sq_of_mem_span (hM : IsSimplexETF M) (hK : 2 ≤ Fintype.card ι) {x : E}
    (hx : x ∈ Submodule.span ℝ (Set.range M)) :
    ∑ k, ⟪x, M k⟫_ℝ ^ 2 =
      (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) * ‖x‖ ^ 2 := by
  sorry

/-- A simplex ETF of `K ≥ 2` vectors needs dimension at least `K - 1`. -/
theorem card_le_finrank_add_one [FiniteDimensional ℝ E] (hM : IsSimplexETF M)
    (hK : 2 ≤ Fintype.card ι) : Fintype.card ι ≤ Module.finrank ℝ E + 1 := by
  sorry

end IsSimplexETF

/-- **Gram-matrix characterisation** of a simplex ETF with `K ≥ 2` vectors:
`Mᵀ M = K/(K-1) • (I - (1/K) 𝟙𝟙ᵀ)`. -/
theorem isSimplexETF_iff_gram [DecidableEq ι] (hK : 2 ≤ Fintype.card ι) (M : ι → E) :
    IsSimplexETF M ↔
      Matrix.gram ℝ M =
        ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) •
          ((1 : Matrix ι ι ℝ) - (1 / (Fintype.card ι : ℝ)) • Matrix.of fun _ _ => (1 : ℝ)) := by
  sorry

/-- The matrix definition of the literature gives a simplex ETF: if `P` has orthonormal columns
then the columns of `√(K/(K-1)) • P (I - (1/K) 𝟙𝟙ᵀ)`, that is the vectors
`√(K/(K-1)) • (Pₖ - (1/K) ∑ⱼ Pⱼ)`, form a simplex ETF. -/
theorem isSimplexETF_of_orthonormal (hK : 2 ≤ Fintype.card ι) {P : ι → E}
    (hP : Orthonormal ℝ P) :
    IsSimplexETF fun k =>
      Real.sqrt ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) •
        (P k - (1 / (Fintype.card ι : ℝ)) • ∑ j, P j) := by
  sorry

/-- Conversely, when the ambient dimension is at least `K`, every simplex ETF arises from the
matrix definition of the literature. -/
theorem IsSimplexETF.exists_orthonormal [FiniteDimensional ℝ E] {M : ι → E}
    (hM : IsSimplexETF M) (hK : 2 ≤ Fintype.card ι)
    (hd : Fintype.card ι ≤ Module.finrank ℝ E) :
    ∃ P : ι → E, Orthonormal ℝ P ∧ ∀ k,
      M k = Real.sqrt ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) •
        (P k - (1 / (Fintype.card ι : ℝ)) • ∑ j, P j) := by
  sorry

/-- **Existence.** A simplex ETF of `K ≥ 2` vectors exists as soon as `K ≤ dim E + 1`. -/
theorem exists_isSimplexETF [FiniteDimensional ℝ E] (hK : 2 ≤ Fintype.card ι)
    (hd : Fintype.card ι ≤ Module.finrank ℝ E + 1) : ∃ M : ι → E, IsSimplexETF M := by
  sorry

/-- A simplex ETF of `K ≥ 2` vectors exists in `E` if and only if `K ≤ dim E + 1`. -/
theorem exists_isSimplexETF_iff [FiniteDimensional ℝ E] (hK : 2 ≤ Fintype.card ι) :
    (∃ M : ι → E, IsSimplexETF M) ↔ Fintype.card ι ≤ Module.finrank ℝ E + 1 :=
  ⟨fun ⟨_, hM⟩ => hM.card_le_finrank_add_one hK, exists_isSimplexETF hK⟩

end NeuralCollapse
