import Mathlib

open CategoryTheory AlgebraicGeometry

namespace Q484.Local

universe u

theorem finiteGroundMaps (K L : Type u) [Field K] [NumberField K] [Field L] [CharZero L] :
    Finite (Spec (.of L) ⟶ Spec (.of K)) := by
  refine Finite.of_surjective (fun φ : K →ₐ[ℚ] L =>
    Spec.map (CommRingCat.ofHom φ.toRingHom)) ?_
  intro f
  refine ⟨(Spec.preimage f).hom.toRatAlgHom, ?_⟩
  exact Spec.map_preimage f

end Q484.Local
