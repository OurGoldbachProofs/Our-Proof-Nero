import Q484.Crystal.TraceCanonicalChart

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal
universe u
set_option maxHeartbeats 1700000
variable {B L : Type u} [CommRing B] [Field L]
    (i : B →+* L) (Z : WeierstrassCurve.Affine B)
    {X : Scheme.{u}} (j : Spec (.of Z.CoordinateRing) ⟶ X) [IsOpenImmersion j]
    (E : WeierstrassCurve L) [E.IsElliptic] (he : E = Z.map i)
    (o : Spec (.of B) ⟶ X) (ho : Disjoint (Set.range o) (Set.range j))
    (b : X ⟶ Spec (.of B)) (sectionO : o ≫ b = 𝟙 _)
    (hbase : j ≫ b = Spec.map (CommRingCat.ofHom (algebraMap B Z.CoordinateRing)))

include sectionO hbase in
theorem trace_canonical_over (P : E.toAffine.Point) :
    (traceCanonicalChart i Z j E he o ho).point P ≫ b = Spec.map (CommRingCat.ofHom i) := by
  by_cases h : P = 0
  · rw [h,trace_canonical_zero,Category.assoc,sectionO,Category.comp_id]
  obtain ⟨g,hg,rfl⟩ := trace_ring_point_surj i Z E he P h
  rw [TraceFiberChart.affine,Category.assoc,hbase,← Spec.map_comp]
  apply congrArg Spec.map
  ext x
  exact hg x

include sectionO hbase in
theorem trace_canonical_cover (P : Spec (.of L) ⟶ X)
    (base : P ≫ b = Spec.map (CommRingCat.ofHom i))
    (cover : (∃ g, g ≫ o = P) ∨ (∃ g, g ≫ j = P)) :
    ∃! x, (traceCanonicalChart i Z j E he o ho).point x = P := by
  let C := traceCanonicalChart i Z j E he o ho
  suffices ∃ x, C.point x = P by
    obtain ⟨x,hx⟩ := this
    exact ⟨x,hx,fun y hy => C.faithful (hy.trans hx.symm)⟩
  rcases cover with ⟨g,rfl⟩ | ⟨g,rfl⟩
  · rw [Category.assoc,sectionO,Category.comp_id] at base
    refine ⟨0,?_⟩
    unfold C
    rw [trace_canonical_zero,base]
  · rw [Category.assoc,hbase] at base
    let f := (Spec.preimage g).hom
    have hf : ∀ z, f (algebraMap B Z.CoordinateRing z) = i z := by
      have e : CommRingCat.ofHom (algebraMap B Z.CoordinateRing) ≫ Spec.preimage g =
          CommRingCat.ofHom i := by
        apply Spec.map_injective
        rw [Spec.map_comp,Spec.map_preimage,base]
      exact fun z => ConcreteCategory.congr_hom e z
    refine ⟨traceRingPoint i Z E he f hf,?_⟩
    rw [C.affine]
    change Spec.map (Spec.preimage g) ≫ j = _
    rw [Spec.map_preimage]

end Q484.Crystal

