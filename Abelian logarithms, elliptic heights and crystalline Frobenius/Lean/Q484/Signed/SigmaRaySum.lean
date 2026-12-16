import Q484.Signed.SigmaRayODE
import Q484.Signed.SigmaRayExpansion
import Q484.Signed.SigmaRayChord
import Q484.Signed.CMRayDerivative

namespace Q484.Signed
open Q484.Crystal PowerSeries

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K] [IsAlgClosed K]
    {E : WeierstrassCurve K} [E.IsElliptic] {v : PowerSeries K}
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (d : SigmaFormalChart E v)

set_option maxHeartbeats 1500000 in
theorem sigma_ray_sum (a b : Kˣ) (hsum : (a : K) + (b : K) ≠ 0)
    (r s : LaurentSeries K) (nx : cmRayX h1 h3 d a ≠ cmRayX h1 h3 d b)
    (ch : chordEquations (E.map (algebraMap K (LaurentSeries K)))
      (cmRayX h1 h3 d a) (cmRayY h1 h3 d a) (cmRayX h1 h3 d b) (cmRayY h1 h3 d b) r s)
    (os : s.order < 0)
    (he : s^2 = r^3 + algebraMap K (LaurentSeries K) E.a₂*r^2 +
      algebraMap K (LaurentSeries K) E.a₄*r + algebraMap K (LaurentSeries K) E.a₆) :
    r = cmRayX h1 h3 d (Units.mk0 _ hsum) ∧ s = cmRayY h1 h3 d (Units.mk0 _ hsum) :=
  sigma_ray_coordinates E d (Units.mk0 _ hsum) r s os he
    (cm_ray_derivative h1 h3 d a b r s nx ch) h1 h3

set_option maxHeartbeats 2000000 in
theorem sigma_ray_add (a b : Kˣ) (hab : (a : K) ≠ (b : K))
    (hsum : (a : K) + (b : K) ≠ 0) :
    cmRayX h1 h3 d a ≠ cmRayX h1 h3 d b ∧
    chordEquations (E.map (algebraMap K (LaurentSeries K)))
      (cmRayX h1 h3 d a) (cmRayY h1 h3 d a) (cmRayX h1 h3 d b) (cmRayY h1 h3 d b)
      (cmRayX h1 h3 d (Units.mk0 _ hsum)) (cmRayY h1 h3 d (Units.mk0 _ hsum)) := by
  obtain ⟨_,oy,eq,hx,ht,_⟩ := sigmaCanonical_spec h1 h3 d
  have short (l : Kˣ) := sigma_short_scale E (traceGenericX E.toAffine)
    (traceGenericY E.toAffine) (sigmaCanonical h1 h3 d 0) l h1 h3 eq
  obtain ⟨tx,ty⟩ := sigma_ray_expansion E d _ _ oy hx ht a
  obtain ⟨tu,tv⟩ := sigma_ray_expansion E d _ _ oy hx ht b
  obtain ⟨nx,r,s,ch,he,_,os⟩ := sigma_ray_chord E h1 h3 a b hab hsum
    (cmRayX h1 h3 d a) (cmRayY h1 h3 d a) (cmRayX h1 h3 d b) (cmRayY h1 h3 d b)
    (short a) (short b) tx ty tu tv
  obtain ⟨hr,hs⟩ := sigma_ray_sum h1 h3 d a b hsum r s nx ch (by omega) he
  rw [hr,hs] at ch
  exact ⟨nx,ch⟩

end Q484.Signed
