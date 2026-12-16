import Mathlib

namespace Q484.Crystal

open scoped TensorProduct

variable {A B C : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] [Algebra A B] [Module.Finite A B]
    [CommRing C] [Algebra A C]

/-- A finite algebra over a local ring has no nonempty clopen
summand with empty closed fibre. -/
theorem idempotent_zero_of_special_fibre (A : Type*) [CommRing A] [IsLocalRing A]
    {D : Type*} [CommRing D] [Algebra A D] [Module.Finite A D]
    (e : D) (he : e * e = e)
    (hz : Ideal.Quotient.mk ((IsLocalRing.maximalIdeal A).map (algebraMap A D)) e = 0) :
    e = 0 := by
  have hj : e ∈ Ideal.jacobson (⊥ : Ideal D) := by
    apply Ideal.mem_sInf.mpr
    intro J hJ
    have : J.IsMaximal := hJ.2
    have hm : J.comap (algebraMap A D) = IsLocalRing.maximalIdeal A :=
      IsLocalRing.eq_maximalIdeal
        (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap A D)
          (Algebra.IsIntegral.isIntegral (R := A) (A := D)) J)
    have hle : (IsLocalRing.maximalIdeal A).map (algebraMap A D) ≤ J :=
      Ideal.map_le_iff_le_comap.mpr hm.ge
    exact hle (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have hu : IsUnit (1 - e) := Ideal.isUnit_of_sub_one_mem_jacobson_bot _ (by
    rw [sub_right_comm, sub_self, zero_sub]
    exact (Ideal.jacobson (⊥ : Ideal D)).neg_mem hj)
  apply hu.mul_right_cancel
  rw [mul_sub, mul_one, he, sub_self, zero_mul]

/-- The complement idempotent cuts out the proposed identity
component. A map from a finite scheme factors through the component
once the pullback of this idempotent vanishes in the closed fibre. -/
theorem clopen_map_lift (e : C) (he : e * e = e) (f : C →ₐ[A] B)
    (hf : Ideal.Quotient.mk ((IsLocalRing.maximalIdeal A).map (algebraMap A B)) (f e) = 0) :
    Ideal.span ({e} : Set C) ≤ RingHom.ker f := by
  rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
  exact idempotent_zero_of_special_fibre A (f e) (by rw [← map_mul, he]) hf

/-- Coordinate-ring version of stability under the identity, inverse
and addition. B is the component algebra and C the ambient group algebra.
The three maps are restrictions of the structure maps to these domains. -/
theorem clopen_subgroup_lift (e : C) (he : e * e = e)
    (unitMap : C →ₐ[A] A) (inverseMap : C →ₐ[A] B)
    (additionMap : C →ₐ[A] (B ⊗[A] B))
    (h1 : Ideal.Quotient.mk ((IsLocalRing.maximalIdeal A).map (algebraMap A A)) (unitMap e) = 0)
    (hi : Ideal.Quotient.mk ((IsLocalRing.maximalIdeal A).map (algebraMap A B)) (inverseMap e) = 0)
    (ha : Ideal.Quotient.mk ((IsLocalRing.maximalIdeal A).map
      (algebraMap A (B ⊗[A] B))) (additionMap e) = 0) :
    Ideal.span ({e} : Set C) ≤ RingHom.ker unitMap ∧
    Ideal.span ({e} : Set C) ≤ RingHom.ker inverseMap ∧
    Ideal.span ({e} : Set C) ≤ RingHom.ker additionMap :=
  ⟨clopen_map_lift e he unitMap h1, clopen_map_lift e he inverseMap hi,
   clopen_map_lift e he additionMap ha⟩

end Q484.Crystal
