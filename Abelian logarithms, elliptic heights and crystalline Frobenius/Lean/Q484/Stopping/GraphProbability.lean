import Q484.Stopping.QuotientDim
import Q484.Stopping.GraphKernel
import Q484.Stopping.Uniform
import Q484.Stopping.Singular

namespace Q484.Stopping
open scoped Classical
open Finset Module

theorem graph_probability {K U A B : Type*} [Field K] [Fintype K]
    [AddCommGroup U] [Module K U] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [Finite U] [Finite A] [Finite B]
    [FiniteDimensional K U] [FiniteDimensional K A] [Fintype (B →ₗ[K] A)]
    (u : U →ₗ[K] A) (v : U →ₗ[K] B) (hi : Function.Injective (u.prod v))
    (he : finrank K U = finrank K A) (hv : v ≠ 0) :
    Fintype.card (B →ₗ[K] A) ≤ Fintype.card K *
      (univ.filter fun f : B →ₗ[K] A => ∃ x : U, x ≠ 0 ∧
        graphProjection f (u x, v x) = 0).card := by
  obtain ⟨hp, hd⟩ := moved_graph_dimensions u v hi he hv
  obtain ⟨j,a,_,hs,ht⟩ := quotient_coordinates u v
  let : Fintype (U ⧸ LinearMap.ker v) := by
    let : Fintype U := Fintype.ofFinite _
    exact Fintype.ofSurjective _ (LinearMap.ker v).mkQ_surjective
  let : Fintype (A ⧸ (LinearMap.ker v).map u) := by
    let : Fintype A := Fintype.ofFinite _
    exact Fintype.ofSurjective _ ((LinearMap.ker v).map u).mkQ_surjective
  let : Fintype ((U ⧸ LinearMap.ker v) →ₗ[K] (A ⧸ (LinearMap.ker v).map u)) :=
    Fintype.ofInjective (fun f => ⇑f) (fun _ _ e => DFunLike.coe_injective e)
  have h := singular_fraction_of_finrank K _ _ hd hp
  have h' := uniform_pullback _ hs (by
    intro b c
    obtain ⟨g,rfl⟩ := hs b
    obtain ⟨k,rfl⟩ := hs c
    exact ⟨restrictedFiberEquiv j _ a g k⟩)
    (fun T => ¬ Function.Injective T) (Fintype.card K)
    (by simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using h)
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at h'
  refine h'.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro f hf
  exact mem_filter.mpr ⟨mem_univ _, graph_kernel_of_not_injective u v f _ (ht f)
    (mem_filter.mp hf).2⟩

end Q484.Stopping
