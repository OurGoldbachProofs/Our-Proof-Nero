import Mathlib

open CategoryTheory AlgebraicGeometry

namespace Q484.Geometry

universe u

/-- The local ring homomorphism at each point of a smooth morphism
has the infinitesimal lifting property. -/
theorem smooth_stalk_formallySmooth {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Smooth f] (x : X) : (f.stalkMap x).hom.FormallySmooth := by
  rw [← Scheme.Hom.mem_smoothLocus, f.smoothLocus_eq_top]
  exact Set.mem_univ x

/-- Solve the commutative square of ordinary ring maps used by a dual
number tangent vector, allowing any nilpotent kernel. -/
theorem lift_formallySmooth_square {R S B C : Type*}
    [CommRing R] [CommRing S] [CommRing B] [CommRing C]
    (i : R →+* S) (hi : i.FormallySmooth) (t : R →+* B)
    (e : S →+* C) (q : B →+* C) (hc : e.comp i = q.comp t)
    (hq : Function.Surjective q) (hn : IsNilpotent (RingHom.ker q)) :
    ∃ l : S →+* B, l.comp i = t ∧ q.comp l = e := by
  letI := i.toAlgebra
  letI := t.toAlgebra
  letI := (q.comp t).toAlgebra
  haveI : Algebra.FormallySmooth R S := hi
  let a : S →ₐ[R] C := { e with commutes' := fun r => DFunLike.congr_fun hc r }
  let b : B →ₐ[R] C := { q with commutes' := fun _ => rfl }
  let l := Algebra.FormallySmooth.liftOfSurjective a b hq hn
  refine ⟨l.toRingHom, RingHom.ext (fun r => l.commutes r), ?_⟩
  exact RingHom.ext (fun x => DFunLike.congr_fun
    (Algebra.FormallySmooth.comp_liftOfSurjective a b hq hn) x)

end Q484.Geometry
