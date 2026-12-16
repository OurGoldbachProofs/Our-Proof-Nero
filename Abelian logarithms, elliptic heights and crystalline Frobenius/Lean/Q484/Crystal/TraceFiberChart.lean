import Q484.Crystal.TraceGlobalPoints
import Q484.Crystal.TraceRingFaithful
import Q484.Crystal.TraceSpecialWitness

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal
universe u
set_option maxHeartbeats 2500000
variable {B L : Type u} [CommRing B] [Field L]
    (i : B →+* L) (Z : WeierstrassCurve.Affine B)
    {X : Scheme.{u}} (j : Spec (.of Z.CoordinateRing) ⟶ X) [Mono j]
    (E : WeierstrassCurve L) [E.IsElliptic] (he : E = Z.map i)

theorem trace_fiber_chart_exists (O : Spec (.of L) ⟶ X)
    (outside : ∀ g : Z.CoordinateRing →+* L, O ≠ Spec.map (CommRingCat.ofHom g) ≫ j) :
    ∃ C : TraceFiberChart i Z j E he, C.point 0 = O := by
  classical
  have ex (P : E.toAffine.Point) : ∃ x : Spec (.of L) ⟶ X,
      (P = 0 → x = O) ∧ (∀ (f : Z.CoordinateRing →+* L)
      (hf : ∀ z, f (algebraMap B Z.CoordinateRing z) = i z),
      traceRingPoint i Z E he f hf = P → x = Spec.map (CommRingCat.ofHom f) ≫ j) := by
    by_cases hp : P = 0
    · refine ⟨O,fun _ => rfl,fun f hf h => ?_⟩
      exact (WeierstrassCurve.Affine.Point.some_ne_zero _ (h.trans hp)).elim
    obtain ⟨g,hg,gp⟩ := trace_ring_point_surj i Z E he P hp
    refine ⟨Spec.map (CommRingCat.ofHom g) ≫ j,fun e => (hp e).elim,fun f hf h => ?_⟩
    have eq := trace_ring_faithful i Z E he g hg f hf (gp.trans h.symm)
    rw [eq]
  choose point zero affine using ex
  have inj : Function.Injective point := by
    intro P Q eq
    by_cases hp : P = 0
    · by_cases hq : Q = 0
      · exact hp.trans hq.symm
      obtain ⟨g,hg,gq⟩ := trace_ring_point_surj i Z E he Q hq
      exact (outside g ((zero P hp).symm.trans (eq.trans (affine Q g hg gq)))).elim
    obtain ⟨f,hf,fp⟩ := trace_ring_point_surj i Z E he P hp
    by_cases hq : Q = 0
    · exact (outside f ((zero Q hq).symm.trans (eq.symm.trans (affine P f hf fp)))).elim
    obtain ⟨g,hg,gq⟩ := trace_ring_point_surj i Z E he Q hq
    rw [affine P f hf fp,affine Q g hg gq] at eq
    have e := Spec.map_injective ((cancel_mono j).mp eq)
    have e' : f = g := RingHom.ext fun t => ConcreteCategory.congr_hom e t
    subst g
    exact fp.symm.trans gq
  exact ⟨⟨point,inj,fun g hg => affine _ g hg rfl⟩,zero _ rfl⟩

end Q484.Crystal
