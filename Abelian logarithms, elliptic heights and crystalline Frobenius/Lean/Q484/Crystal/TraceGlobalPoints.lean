import Q484.Crystal.TraceSchemePoints

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal
universe u
set_option maxHeartbeats 2000000
variable {B L R : Type u} [CommRing B] [Field L] [CommRing R] [Algebra B R]
    (i : B →+* L) (Z T : WeierstrassCurve.Affine B)
    {X Y : Scheme.{u}} (j : Spec (.of Z.CoordinateRing) ⟶ X)
    (k : Spec (.of T.CoordinateRing) ⟶ Y)
    (E V : WeierstrassCurve L) [E.IsElliptic] [V.IsElliptic]
    (he : E = Z.map i) (hv : V = T.map i)

structure TraceFiberChart where
  point : E.toAffine.Point → (Spec (.of L) ⟶ X)
  faithful : Function.Injective point
  affine : ∀ (g : Z.CoordinateRing →+* L)
    (hg : ∀ z, g (algebraMap B Z.CoordinateRing z) = i z),
    point (traceRingPoint i Z E he g hg) = Spec.map (CommRingCat.ofHom g) ≫ j

theorem trace_scheme_points_of_global
    (C : TraceFiberChart i Z j E he) (D : TraceFiberChart i T k V hv)
    (u : X ⟶ Y) (q : E.toAffine.Point → V.toAffine.Point)
    (act : ∀ P, C.point P ≫ u = D.point (q P))
    [Algebra Z.CoordinateRing R] [IsScalarTower B Z.CoordinateRing R]
    (π : Spec (.of R) ⟶ Spec (.of T.CoordinateRing))
    (hπ : π ≫ Spec.map (CommRingCat.ofHom (algebraMap B T.CoordinateRing)) =
      Spec.map (CommRingCat.ofHom (algebraMap B R)))
    (square : Spec.map (CommRingCat.ofHom (algebraMap Z.CoordinateRing R)) ≫ j ≫ u =
      π ≫ k) : TraceSchemePoints i Z T π E V he hv q := by
  intro f hf
  let φ := traceSchemePull π hπ
  let g := f.comp φ.toRingHom
  have e : Spec.map (CommRingCat.ofHom f) ≫ π = Spec.map (CommRingCat.ofHom g) := by
    change _ = Spec.map (CommRingCat.ofHom φ.toRingHom ≫ CommRingCat.ofHom f)
    rw [Spec.map_comp,traceSchemePull_spec]
  refine ⟨g,trace_eval_target i T φ f hf,e,?_⟩
  apply D.faithful
  rw [← act,C.affine,D.affine,← e]
  change (Spec.map (CommRingCat.ofHom (algebraMap Z.CoordinateRing R) ≫
    CommRingCat.ofHom f) ≫ j) ≫ u = _
  rw [Spec.map_comp,Category.assoc,Category.assoc,square,Category.assoc]

end Q484.Crystal

