import Q484.Crystal.TraceRingPoint
import Q484.Crystal.TraceLocalizationEval

namespace Q484.Crystal
open WeierstrassCurve.Affine IsLocalRing
variable {B k : Type*} [CommRing B] [Field k]

theorem trace_ring_point_surj (i : B →+* k) (Z : WeierstrassCurve.Affine B)
    (U : WeierstrassCurve k) [U.IsElliptic] (he : U = Z.map i)
    (P : U.toAffine.Point) (hp : P ≠ 0) :
    ∃ (v : Z.CoordinateRing →+* k) (hv : ∀ z, v (algebraMap B Z.CoordinateRing z) = i z),
      traceRingPoint i Z U he v hv = P := by
  subst U
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    obtain ⟨v,hv,hx,hy,_⟩ := traceLocalizationEval i Z 1
      (Localization.Away (1 : Z.CoordinateRing)) x y h.1
    refine ⟨v,hv,?_⟩
    apply affineCoords_inj (Z.map i).toAffine (Point.some_ne_zero _) hp
    funext b
    cases b
    · exact hx
    · exact hy

private theorem trace_nonzero_of_nonScalar {G : Type*} [AddCommGroup G]
    (β : AddMonoid.End G) (h : ∀ m : ℤ, β ≠ (m : AddMonoid.End G)) : β ≠ 0 := by
  simpa only [Int.cast_zero] using h 0

theorem trace_special_witness [IsLocalRing B] [DecidableEq (ResidueField B)] (Z : WeierstrassCurve.Affine B)
    (U : WeierstrassCurve (ResidueField B)) [U.IsElliptic] (he : U = Z.map (residue B))
    (β : AddMonoid.End U.toAffine.Point)
    (nonScalar : ∀ m : ℤ, β ≠ (m : AddMonoid.End U.toAffine.Point)) :
    ∃ (P : U.toAffine.Point) (v : Z.CoordinateRing →+* ResidueField B)
      (hv : ∀ z, v (algebraMap B Z.CoordinateRing z) = residue B z),
      P ≠ 0 ∧ β P ≠ 0 ∧ traceRingPoint (residue B) Z U he v hv = P := by
  have hn := trace_nonzero_of_nonScalar β nonScalar
  obtain ⟨P,hp⟩ : ∃ P, β P ≠ 0 := by
    by_contra! h
    exact hn (AddMonoidHom.ext h)
  have hp0 : P ≠ 0 := fun h => hp (by rw [h,map_zero])
  obtain ⟨v,hv,h⟩ := trace_ring_point_surj (residue B) Z U he P hp0
  exact ⟨P,v,hv,hp0,hp,h⟩

end Q484.Crystal
