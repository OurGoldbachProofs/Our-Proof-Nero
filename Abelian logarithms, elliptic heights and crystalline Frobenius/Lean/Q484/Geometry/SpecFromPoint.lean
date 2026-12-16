import Q484.Geometry.AffineEval
import Q484.Geometry.SpecFamily

open CategoryTheory AlgebraicGeometry

namespace Q484.Geometry

private theorem affineRingPoint {K L : Type} [Field K] [NontriviallyNormedField L]
    [Algebra K L] (Y : Over (Spec (.of K))) (V : Y.left.Opens) (hV : IsAffineOpen V)
    (x : Over.mk (fieldSpecMap K L) ⟶ Y) (hx : x.left (⊥ : PrimeSpectrum L) ∈ V) :
    ∃ r : Γ(Y.left, V) →+* L, Spec.map (CommRingCat.ofHom r) ≫ hV.fromSpec = x.left := by
  letI := sectionAlgebra (A := Y) V
  exact ⟨(ambientEval V x hx).toRingHom, ambientEval_fromSpec V x hx hV⟩

/-- The structural map fixes the K-algebra structure used to describe
a field point in the affine open. -/
theorem exists_specFamily_of_point {K L : Type} [Field K] [NontriviallyNormedField L]
    [Algebra K L] (Y : Over (Spec (.of K))) (V : Y.left.Opens) (hV : IsAffineOpen V)
    [Algebra K Γ(Y.left, V)]
    (hbase : hV.fromSpec ≫ Y.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(Y.left, V))))
    (x : Over.mk (fieldSpecMap K L) ⟶ Y) (hx : x.left (⊥ : PrimeSpectrum L) ∈ V) :
    ∃ φ : Γ(Y.left, V) →ₐ[K] L, (specFamily φ).left ≫ hV.fromSpec = x.left := by
  obtain ⟨r, he⟩ := affineRingPoint Y V hV x hx
  have hc : CommRingCat.ofHom (algebraMap K Γ(Y.left, V)) ≫ CommRingCat.ofHom r =
      CommRingCat.ofHom (algebraMap K L) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← hbase, ← Category.assoc, he]
    exact Over.w x
  exact ⟨{ r with commutes' := fun k => ConcreteCategory.congr_hom hc k }, he⟩

end Q484.Geometry
