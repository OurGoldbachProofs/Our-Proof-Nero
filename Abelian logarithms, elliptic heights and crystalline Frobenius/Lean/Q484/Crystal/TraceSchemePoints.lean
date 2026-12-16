import Q484.Crystal.TraceSchemePull
import Q484.Crystal.TraceMorphismPoints

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal

universe u
variable {B L A : Type u} [CommRing B] [Field L] [CommRing A] [Algebra B A]
    (i : B →+* L) (Z T : WeierstrassCurve.Affine B) [Algebra Z.CoordinateRing A]
    [IsScalarTower B Z.CoordinateRing A]
    (π : Spec (.of A) ⟶ Spec (.of T.CoordinateRing))
    (hπ : π ≫ Spec.map (CommRingCat.ofHom (algebraMap B T.CoordinateRing)) =
      Spec.map (CommRingCat.ofHom (algebraMap B A)))
    (E V : WeierstrassCurve L) [E.IsElliptic] [V.IsElliptic]
    (he : E = Z.map i) (hv : V = T.map i) (q : E.toAffine.Point → V.toAffine.Point)

def TraceSchemePoints : Prop :=
  ∀ (f : A →+* L) (hf : ∀ z, f (algebraMap B A z) = i z),
    ∃ (g : T.CoordinateRing →+* L) (hg : ∀ z, g (algebraMap B T.CoordinateRing z) = i z),
      Spec.map (CommRingCat.ofHom f) ≫ π = Spec.map (CommRingCat.ofHom g) ∧
      q (traceRingPoint i Z E he (f.comp (algebraMap Z.CoordinateRing A))
        (trace_eval_source i Z f hf)) = traceRingPoint i T V hv g hg

theorem trace_morphism_points_of_scheme
    (h : TraceSchemePoints i Z T π E V he hv q) :
    TraceMorphismPoints i Z T (traceSchemePull π hπ) E V he hv q := by
  intro f hf
  obtain ⟨g,hg,e,eq⟩ := h f hf
  have hm : g = f.comp (traceSchemePull π hπ).toRingHom := by
    have c : CommRingCat.ofHom g =
        CommRingCat.ofHom (traceSchemePull π hπ).toRingHom ≫ CommRingCat.ofHom f := by
      apply Spec.map_injective
      rw [Spec.map_comp,traceSchemePull_spec]
      exact e.symm
    exact RingHom.ext fun t => ConcreteCategory.congr_hom c t
  subst g
  exact eq

end Q484.Crystal
