import Mathlib

namespace Q484.CrystalFull
open scoped Pointwise
open IsIntegralClosure

variable {K : Type*} [Field K] [CharZero K] [IsGalois ℚ K]

set_option maxHeartbeats 750000 in
theorem integral_center_conjugate
    (P Q : Ideal (integralClosure ℤ K)) [P.IsPrime] [Q.IsPrime]
    (h : P.under ℤ = Q.under ℤ) :
    ∃ g : K ≃ₐ[ℚ] K, ∀ x : integralClosure ℤ K,
      x ∈ P ↔ ∃ y : integralClosure ℤ K, g x.val = y.val ∧ y ∈ Q := by
  let B := integralClosure ℤ K
  letI := IsIntegralClosure.MulSemiringAction ℤ ℚ K B
  letI : TopologicalSpace B := ⊥
  letI : DiscreteTopology B := ⟨rfl⟩
  have act (g : K ≃ₐ[ℚ] K) (x : B) : (g • x : B).val = g x.val :=
    algebraMap_galRestrict_apply ℤ g x
  haveI : Algebra.IsInvariant ℤ B (K ≃ₐ[ℚ] K) := by
    refine ⟨fun x hx => ?_⟩
    have fix : x.val ∈ Set.range (algebraMap ℚ K) := by
      apply (InfiniteGalois.mem_range_algebraMap_iff_fixed x.val).mpr
      intro g
      exact (act g x).symm.trans (congrArg Subtype.val (hx g))
    obtain ⟨q,hq⟩ := fix
    have hint : IsIntegral ℤ x.val := x.property
    rw [← hq,isIntegral_algebraMap_iff] at hint
    obtain ⟨n,rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
    refine ⟨n,Subtype.ext ?_⟩
    rw [← IsScalarTower.algebraMap_apply] at hq
    exact hq
  haveI : ContinuousSMul (K ≃ₐ[ℚ] K) B := by
    refine continuousSMul_iff_stabilizer_isOpen.mpr (show ∀ x : B, IsOpen (MulAction.stabilizer (K ≃ₐ[ℚ] K) x : Set (K ≃ₐ[ℚ] K)) from ?_)
    intro x
    have eq : (MulAction.stabilizer (K ≃ₐ[ℚ] K) x : Set (K ≃ₐ[ℚ] K)) =
        (MulAction.stabilizer (K ≃ₐ[ℚ] K) x.val : Set (K ≃ₐ[ℚ] K)) := by
      ext g
      change g • x = x ↔ g x.val = x.val
      rw [← act,Subtype.ext_iff]
    rw [eq]
    exact stabilizer_isOpen_of_isIntegral (K := ℚ) x.val
  obtain ⟨g,hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (G := K ≃ₐ[ℚ] K) P Q h
  refine ⟨g,fun x => ⟨fun hx => ⟨g • x, (act g x).symm, ?_⟩, ?_⟩⟩
  · rw [hg]
    exact (Ideal.smul_mem_pointwise_smul_iff (a := g)).mpr hx
  · rintro ⟨y,hy,hyQ⟩
    have eq : g • x = y := Subtype.ext ((act g x).trans hy)
    rw [hg,← eq] at hyQ
    exact (Ideal.smul_mem_pointwise_smul_iff (a := g)).mp hyQ

end Q484.CrystalFull

