import Q484.Crystal.TraceGlobalPoints
import Q484.Crystal.TraceSpecialWitness

open CategoryTheory AlgebraicGeometry IsLocalRing
namespace Q484.Crystal
universe u
set_option maxHeartbeats 2000000

theorem trace_global_witness {B : Type u} [CommRing B] [IsLocalRing B] [DecidableEq (ResidueField B)]
    (Z T : WeierstrassCurve.Affine B)
    {X Y : Scheme.{u}} (j : Spec (.of Z.CoordinateRing) ⟶ X)
    (k : Spec (.of T.CoordinateRing) ⟶ Y)
    (U : WeierstrassCurve (ResidueField B)) [U.IsElliptic]
    (he : U = Z.map (residue B)) (hv : U = T.map (residue B))
    (C : TraceFiberChart (residue B) Z j U he) (D : TraceFiberChart (residue B) T k U hv)
    (u : X ⟶ Y) (β : AddMonoid.End U.toAffine.Point)
    (nonScalar : ∀ m : ℤ, β ≠ (m : AddMonoid.End U.toAffine.Point))
    (act : ∀ P, C.point P ≫ u = D.point (β P)) :
    ∃ (v : Z.CoordinateRing →+* ResidueField B) (w : T.CoordinateRing →+* ResidueField B),
      (∀ z, v (algebraMap B Z.CoordinateRing z) = residue B z) ∧
      Spec.map (CommRingCat.ofHom v) ≫ j ≫ u = Spec.map (CommRingCat.ofHom w) ≫ k := by
  obtain ⟨P,v,hv',_,hp,hP⟩ := trace_special_witness Z U he β nonScalar
  obtain ⟨w,hw,hQ⟩ := trace_ring_point_surj (residue B) T U hv (β P) hp
  refine ⟨v,w,hv',?_⟩
  rw [← Category.assoc,← C.affine v hv',← D.affine w hw,hP,hQ,act]

end Q484.Crystal


