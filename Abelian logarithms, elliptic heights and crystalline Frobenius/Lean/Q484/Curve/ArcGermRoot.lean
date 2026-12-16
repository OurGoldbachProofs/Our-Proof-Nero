import Mathlib

namespace Q484.Curve
open Polynomial

theorem arcGermRoot {E K G : Type*} [Field E] [Field K] [Algebra E K] [CommRing G]
    (b : K) (hb : IsIntegral E b) (hgen : IntermediateField.adjoin E {b} = ⊤)
    (φ : E →+* G) (g : G) (hg : Polynomial.eval₂ φ g (minpoly E b) = 0) :
    ∃ ψ : K →+* G, (∀ a, ψ (algebraMap E K a) = φ a) ∧ ψ b = g := by
  letI : Fact (Irreducible (minpoly E b)) := ⟨minpoly.irreducible hb⟩
  let j : AdjoinRoot (minpoly E b) →ₐ[E] K :=
    AdjoinRoot.liftAlgHom _ (Algebra.ofId E K) b (minpoly.aeval E b)
  have hj : j (AdjoinRoot.root (minpoly E b)) = b :=
    AdjoinRoot.liftAlgHom_root _ _ _ _
  have hle : IntermediateField.adjoin E {b} ≤ j.fieldRange := by
    apply IntermediateField.adjoin_le_iff.mpr
    exact Set.singleton_subset_iff.mpr ⟨_,hj⟩
  rw [hgen] at hle
  have hsur : Function.Surjective j := fun a => hle (show a ∈ (⊤ : IntermediateField E K)
    from trivial)
  let e := AlgEquiv.ofBijective j ⟨j.injective,hsur⟩
  have he : e.symm b = AdjoinRoot.root (minpoly E b) :=
    e.symm_apply_eq.mpr hj.symm
  letI : Algebra E G := φ.toAlgebra
  have hg' : aeval g (minpoly E b) = 0 := by
    rw [aeval_def]
    exact hg
  let q : AdjoinRoot (minpoly E b) →ₐ[E] G :=
    AdjoinRoot.liftAlgHom _ (Algebra.ofId E G) g hg'
  refine ⟨(q.comp e.symm.toAlgHom).toRingHom,fun a => (q.comp e.symm.toAlgHom).commutes a,?_⟩
  change q (e.symm b) = g
  rw [he]
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

end Q484.Curve
