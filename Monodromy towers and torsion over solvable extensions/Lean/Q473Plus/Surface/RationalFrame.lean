import Q473Plus.Surface.RationalOperator
import Q473Plus.Surface.BracketFullTransport

namespace Q473Plus.Surface
open Matrix
variable {p : ℕ} [Fact p.Prime]

theorem rationalOperator_one (p : ℕ) [Fact p.Prime] :
    rationalOperator p 1 = 1 := by
  ext X i
  change (((algebraMap ℤ_[p] ℚ_[p]).mapMatrix 1) *ᵥ X) i = X i
  rw [map_one,one_mulVec]

theorem rationalOperator_mul (M N : Matrix (Fin 4) (Fin 4) ℤ_[p]) :
    rationalOperator p (M*N) = rationalOperator p M * rationalOperator p N := by
  ext X i
  change (((algebraMap ℤ_[p] ℚ_[p]).mapMatrix (M*N)) *ᵥ X) i = _
  rw [map_mul,← mulVec_mulVec]
  rfl

noncomputable def rationalRing (p : ℕ) [Fact p.Prime] :
    Matrix (Fin 4) (Fin 4) ℤ_[p] →+* ((Fin 4 → ℚ_[p]) →L[ℚ_[p]] (Fin 4 → ℚ_[p])) where
  toFun := rationalOperator p
  map_one' := rationalOperator_one p
  map_mul' := rationalOperator_mul
  map_zero' := map_zero _
  map_add' := map_add _

theorem rational_frame {D t v w : ℤ_[p]} (ht : t ≠ 0)
    (E : (Fin 4 → ℤ_[p]) ≃ₗ[ℤ_[p]] surfaceP D t v w) :
    ∃ F : ((Fin 4 → ℚ_[p]) →L[ℚ_[p]] (Fin 4 → ℚ_[p]))ˣ,
      ∀ X, F.val (rationalVector p X) = rationalVector p (E X).val := by
  let M := Matrix.toLin'.symm (frameEmbedding E)
  let N := Matrix.toLin'.symm (floorCoords E)
  have m (X) : M *ᵥ X = (E X).val := by
    unfold M
    rw [← Matrix.toLin'_apply,LinearEquiv.apply_symm_apply]
    rfl
  have n (X) : N *ᵥ X = floorCoords E X := by
    unfold N
    rw [← Matrix.toLin'_apply,LinearEquiv.apply_symm_apply]
  have mn : M*N = t^4 • (1 : Matrix (Fin 4) (Fin 4) ℤ_[p]) := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro X
    rw [Matrix.toLin'_apply,← mulVec_mulVec,n,m,floorCoords_apply,Matrix.toLin'_apply,
      smul_mulVec,one_mulVec]
  have nm : N*M = t^4 • (1 : Matrix (Fin 4) (Fin 4) ℤ_[p]) := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro X
    rw [Matrix.toLin'_apply,← mulVec_mulVec,m,n,floorCoords_left,Matrix.toLin'_apply,
      smul_mulVec,one_mulVec]
  let s := algebraMap ℤ_[p] ℚ_[p] (t^4)
  have hs : s ≠ 0 := by
    change ((t^4 : ℤ_[p]) : ℚ_[p]) ≠ 0
    exact fun h => pow_ne_zero 4 ht (Subtype.ext h)
  have back : s⁻¹ • (t^4 • (1 : (Fin 4 → ℚ_[p]) →L[ℚ_[p]] (Fin 4 → ℚ_[p]))) = 1 := by
    rw [← IsScalarTower.algebraMap_smul ℚ_[p]]
    exact inv_smul_smul₀ hs _
  refine ⟨⟨rationalOperator p M,s⁻¹ • rationalOperator p N,?_,?_⟩,?_⟩
  · have aux : rationalOperator p M * (s⁻¹ • rationalOperator p N) =
        s⁻¹ • (rationalOperator p M * rationalOperator p N) := by
      apply ContinuousLinearMap.ext
      intro X
      exact map_smul (rationalOperator p M) s⁻¹ (rationalOperator p N X)
    rw [aux,← rationalOperator_mul,mn,map_smul,rationalOperator_one]
    exact back
  · have aux : (s⁻¹ • rationalOperator p N) * rationalOperator p M =
        s⁻¹ • (rationalOperator p N * rationalOperator p M) := by
      apply ContinuousLinearMap.ext
      intro X
      rfl
    rw [aux,← rationalOperator_mul,nm,map_smul,rationalOperator_one]
    exact back
  · intro X
    exact (rationalOperator_apply M X).trans (congrArg _ (m X))

end Q473Plus.Surface


