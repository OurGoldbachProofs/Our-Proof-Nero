import Mathlib

namespace Q484.CrystalFull
open scoped Pointwise
open IsIntegralClosure

variable {K : Type*} [Field K] [CharZero K] [IsGalois ℚ K]

set_option maxHeartbeats 750000 in
theorem integral_stabilizer_lift (P : Ideal (integralClosure ℤ K)) [P.IsPrime]
    (ρ : (integralClosure ℤ K ⧸ P) ≃+* (integralClosure ℤ K ⧸ P)) :
    ∃ g : K ≃ₐ[ℚ] K, ∀ x : integralClosure ℤ K,
      ∃ y : integralClosure ℤ K, g x.val = y.val ∧
        Ideal.Quotient.mk P y = ρ (Ideal.Quotient.mk P x) := by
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
  let e : (B ⧸ P) ≃ₐ[ℤ ⧸ P.under ℤ] (B ⧸ P) :=
    { ρ with
      commutes' := by
        intro x
        obtain ⟨n,rfl⟩ := Ideal.Quotient.mk_surjective x
        have eq : Ideal.Quotient.mk (P.under ℤ) n = (n : ℤ ⧸ P.under ℤ) := by
          simpa using map_intCast (Ideal.Quotient.mk (P.under ℤ)) n
        rw [eq,map_intCast]
        exact map_intCast ρ n }
  obtain ⟨g,hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite
    (G := K ≃ₐ[ℚ] K) (P.under ℤ) P e
  refine ⟨g.val,fun x => ⟨g.val • x,(act _ _).symm,?_⟩⟩
  change Ideal.Quotient.stabilizerHom P (P.under ℤ) (K ≃ₐ[ℚ] K) g
    (Ideal.Quotient.mk P x) = e (Ideal.Quotient.mk P x)
  rw [hg]

end Q484.CrystalFull

