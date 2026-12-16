import Q484.Curve.FieldSigmaRank
import Q484.Curve.ModelInclusion
import Q484.Curve.Saturation
import Q484.Rank.TensorLog

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank Module
open scoped TensorProduct CategoryTheory.MonObj
attribute [local instance] fieldPointModule endTensorModule endTensorTower
set_option maxHeartbeats 1800000

theorem finiteSigmaRows {G R : Type*} [AddCommGroup G] [AddCommGroup R] [Module ℚ R]
    [FiniteDimensional ℚ R] {m : ℕ} (f : Fin m → R →ₗ[ℚ] ℚ ⊗[ℤ] G)
    {U : Submodule ℚ (ℚ ⊗[ℤ] G)} (hu : U = ⨆ i, LinearMap.range (f i)) :
    FiniteDimensional ℚ U := by
  have h : U ≤ LinearMap.range (sigmaEvaluation f) := by
    rw [hu]
    apply iSup_le
    rintro i _ ⟨x,rfl⟩
    refine ⟨Pi.single i x,?_⟩
    change (∑ j, f j ((Pi.single i x : Fin m → R) j)) = _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  exact FiniteDimensional.of_injective _ (Submodule.inclusion_injective h)

theorem rationalInclusionRank {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G →+ H) (he : Function.Injective e) :
    finrank ℚ (Submodule.span ℚ (rationalTensor H '' (e.range : Set H))) =
      finrank ℚ (ℚ ⊗[ℤ] G) := by
  let l := rationalLift ((rationalTensor H).comp e)
  have eq : Submodule.span ℚ (rationalTensor H '' (e.range : Set H)) = LinearMap.range l := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨rationalTensor G x,rationalLift_apply _ x⟩
    · rintro _ ⟨x,rfl⟩
      obtain ⟨a,ha,y,hy⟩ := rationalTensor_denominator x
      have hm := Submodule.subset_span (R := ℚ)
        (show l (rationalTensor G y) ∈ rationalTensor H '' (e.range : Set H) from
          ⟨e y,⟨y,rfl⟩,(rationalLift_apply ((rationalTensor H).comp e) y).symm⟩)
      rw [← hy, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ] at hm
      have hn := (Submodule.span ℚ (rationalTensor H '' (e.range : Set H))).smul_mem (a : ℚ)⁻¹ hm
      rwa [inv_smul_smul₀ (Int.cast_ne_zero.mpr ha : (a : ℚ) ≠ 0)] at hn
  rw [eq]
  exact LinearMap.finrank_range_of_inj (rationalLift_injective e he)

variable {k F : Type} [Field k] [Field F] [Algebra k F] {m : ℕ}
    (A : AbelianVariety F) (B : AbelianVariety k) (iso : A.variety ≅ ambientBase B.variety F)
    [IsMonHom iso.hom] {D : Type*} [DivisionRing D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    (R : (ℚ ⊗[ℤ] fieldEndRing B F) ≃ₐ[ℚ] D)

theorem modelGammaRank :
    letI := fieldEndBasisModule B F R
    let Γ := (modelInclusion A B iso).range
    Basis (Fin m) D (ℚ ⊗[ℤ] B.points) →
    finrank ℚ (Submodule.span ℚ (rationalTensor A.points '' (Γ : Set A.points))) = m * finrank ℚ D := by
  letI := fieldEndBasisModule B F R
  letI := fieldEndBasisTower B F R
  dsimp only
  intro P
  rw [rationalInclusionRank _ (modelInclusion_injective A B iso),
    (P.equivFun.restrictScalars ℚ).finrank_eq, Module.finrank_pi_fintype]
  simp

theorem modelRankSaturation {L V : Type*} [Field L] [CharZero L] [AddCommGroup V] [Module L V]
    (log : A.points →+ V) :
    letI := fieldEndBasisModule B F R
    let Γ := (modelInclusion A B iso).range
    let U := Submodule.span ℚ (rationalTensor A.points '' logPreimage Γ log L)
    Basis (Fin m) D (ℚ ⊗[ℤ] B.points) → FiniteDimensional ℚ U →
    finrank ℚ U = m * finrank ℚ D → logPreimage Γ log L = divisionSet Γ := by
  letI := fieldEndBasisModule B F R
  dsimp only
  intro P hfin hu
  refine saturation_of_block_ranks _ log (rationalTensor A.points) ?_ rfl
    (modelGammaRank A B iso R P) hu.le
  intro x hx
  obtain ⟨a,ha,hx⟩ := (rationalTensor_eq_zero_iff x).mp hx
  cases a with
  | ofNat n => exact ⟨n, Nat.pos_of_ne_zero (fun h => ha (by rw [h]; rfl)), by simpa using hx⟩
  | negSucc n => exact ⟨n+1, Nat.succ_pos n, by simpa using hx⟩

end Q484.Curve
