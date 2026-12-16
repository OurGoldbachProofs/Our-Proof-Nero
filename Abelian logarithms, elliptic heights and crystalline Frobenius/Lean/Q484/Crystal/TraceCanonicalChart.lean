import Q484.Crystal.TraceFiberChart

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal
universe u
set_option maxHeartbeats 2000000
variable {B L : Type u} [CommRing B] [Field L]
    (i : B →+* L) (Z : WeierstrassCurve.Affine B)
    {X : Scheme.{u}} (j : Spec (.of Z.CoordinateRing) ⟶ X) [IsOpenImmersion j]
    (E : WeierstrassCurve L) [E.IsElliptic] (he : E = Z.map i)

theorem trace_chart_canonical (zero : Spec (.of B) ⟶ X)
    (outside : Disjoint (Set.range zero) (Set.range j)) :
    ∃! C : TraceFiberChart i Z j E he,
      C.point 0 = Spec.map (CommRingCat.ofHom i) ≫ zero := by
  have ho : ∀ g : Z.CoordinateRing →+* L,
      Spec.map (CommRingCat.ofHom i) ≫ zero ≠ Spec.map (CommRingCat.ofHom g) ≫ j := by
    intro g e
    let p : PrimeSpectrum L := ⊥
    have hp := congrArg (fun f : Spec (.of L) ⟶ X => f p) e
    exact Set.disjoint_left.mp outside ⟨Spec.map (CommRingCat.ofHom i) p,rfl⟩
      ⟨Spec.map (CommRingCat.ofHom g) p,hp.symm⟩
  obtain ⟨C,hC⟩ := trace_fiber_chart_exists i Z j E he _ ho
  refine ⟨C,hC,?_⟩
  intro D hD
  have e : D.point = C.point := by
    funext P
    by_cases hp : P = 0
    · rw [hp,hC,hD]
    obtain ⟨f,hf,rfl⟩ := trace_ring_point_surj i Z E he P hp
    rw [D.affine,C.affine]
  cases C
  cases D
  simp only at e
  cases e
  rfl

noncomputable def traceCanonicalChart (zero : Spec (.of B) ⟶ X)
    (outside : Disjoint (Set.range zero) (Set.range j)) : TraceFiberChart i Z j E he :=
  (trace_chart_canonical i Z j E he zero outside).exists.choose

theorem trace_canonical_zero (zero : Spec (.of B) ⟶ X)
    (outside : Disjoint (Set.range zero) (Set.range j)) :
    (traceCanonicalChart i Z j E he zero outside).point 0 =
      Spec.map (CommRingCat.ofHom i) ≫ zero :=
  (trace_chart_canonical i Z j E he zero outside).exists.choose_spec

end Q484.Crystal

