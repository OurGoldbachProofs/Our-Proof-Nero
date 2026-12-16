import Q484.Criterion.Complement

namespace Q484.Stopping

open Finset
open scoped Classical

/-- L1247. Split off one coordinate, then transport the singular-map
count back along the resulting domain equivalence. -/
theorem singular_fraction_of_finrank (K U V : Type*) [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [Fintype K] [Fintype U] [Fintype V] [Fintype (U →ₗ[K] V)]
    [FiniteDimensional K U] [FiniteDimensional K V]
    (hd : Module.finrank K U = Module.finrank K V)
    (hp : 0 < Module.finrank K U) :
    Fintype.card (U →ₗ[K] V) ≤ Fintype.card K *
      (univ.filter (fun f : U →ₗ[K] V => ¬ Function.Injective f)).card := by
  let W := Fin (Module.finrank K U - 1) → K
  have hw : Module.finrank K (W × K) = Module.finrank K U := by
    rw [Module.finrank_prod, Module.finrank_self]
    unfold W
    rw [Module.finrank_pi, Fintype.card_fin]
    omega
  let e : (W × K) ≃ₗ[K] U := LinearEquiv.ofFinrankEq _ _ hw
  let d : (W × K) ≃ₗ[K] V := LinearEquiv.ofFinrankEq _ _ (hw.trans hd)
  have hs : Fintype.card V = Fintype.card K * Fintype.card W := by
    rw [← Fintype.card_congr d.toEquiv, Fintype.card_prod, mul_comm]
  let : Fintype (W →ₗ[K] V) := Fintype.ofInjective
    (fun f : W →ₗ[K] V => (f : W → V)) (fun _ _ h => LinearMap.ext (congrFun h))
  let : Fintype (W × K →ₗ[K] V) := Fintype.ofInjective
    (fun f : W × K →ₗ[K] V => (f : W × K → V)) (fun _ _ h => LinearMap.ext (congrFun h))
  let E : (W × K →ₗ[K] V) ≃ (U →ₗ[K] V) :=
    { toFun := fun f => f.comp e.symm.toLinearMap
      invFun := fun f => f.comp e.toLinearMap
      left_inv := by intro f; apply LinearMap.ext; intro x; simp
      right_inv := by intro f; apply LinearMap.ext; intro x; simp }
  have h := Criterion.singular_fraction (U := W) (K := K) (V := V) hs
  rw [← Fintype.card_congr E]
  refine h.trans (Nat.mul_le_mul_left _ ?_)
  apply card_le_card_of_injOn E
  · intro f hf
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro hi
    apply (mem_filter.mp hf).2
    intro x y hxy
    apply e.injective
    apply hi
    change f (e.symm (e x)) = f (e.symm (e y))
    simpa using hxy
  · exact E.injective.injOn

end Q484.Stopping
