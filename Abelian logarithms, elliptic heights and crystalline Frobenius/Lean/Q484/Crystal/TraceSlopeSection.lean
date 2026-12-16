import Q484.Crystal.TraceSlopeOutside
import Q484.Crystal.TraceSlopeOrbit
import Q484.Crystal.TraceSlopeTelescope
import Q484.Crystal.TraceSlopeIntegral
import Q484.Crystal.TraceSlopeCoordinate

namespace Q484.Crystal
open IsLocalRing
set_option maxHeartbeats 1400000

theorem trace_slope_section {A K : Type*} [CommRing A] [IsLocalRing A] [Field K]
    [DecidableEq (ResidueField A)] (i : A →+* K)
    (W : WeierstrassCurve.Affine (ResidueField A)) [W.IsElliptic]
    (N : ℕ) (positive : 0 < N) (unit : IsUnit (N : A))
    (card : Nat.card {P : W.Point // N • P = 0} = N^2)
    (x y : W.Point → A) (d : W.Point → K)
    (red : ∀ P, N • P = 0 → P ≠ 0 → residue A (x P) = affineCoords W P false)
    (addition : ∀ P Q, N • P = 0 → N • Q = 0 → P ≠ 0 → Q ≠ 0 →
      residue A (x P) ≠ residue A (x Q) →
      d (P+Q) = d P + d Q - (i (y P)-i (y Q))/(i (x P)-i (x Q)))
    (T : W.Point) (hT : N • T = 0) (nz : T ≠ 0) :
    ∃ a : A, i a = d T := by
  obtain ⟨R,hR,outside⟩ := trace_slope_outside card T hT nz positive
  have tors (n : ℕ) : N • (R+n • T) = 0 := by
    rw [nsmul_add,← mul_nsmul,Nat.mul_comm n N,mul_nsmul,hT,hR,nsmul_zero,add_zero]
  have sep (n : ℕ) : residue A (x (R+n • T)) ≠ residue A (x T) := by
    obtain ⟨ne,ht,hn,_⟩ := trace_slope_orbit_outside hT outside n
    rw [red _ (tors n) ne,red _ hT nz]
    exact (trace_slope_coordinate W T _ nz ne ht hn).symm
  apply trace_slope_integral i N unit (x T) (y T)
    (fun n => x (R+n • T)) (fun n => y (R+n • T)) (fun n _ => sep n) (d T)
  apply trace_slope_telescope d R T N _ hT
  intro n _
  rw [add_nsmul,one_nsmul,← add_assoc]
  exact addition _ T (tors n) hT (trace_slope_orbit_outside hT outside n).1 nz (sep n)

end Q484.Crystal



