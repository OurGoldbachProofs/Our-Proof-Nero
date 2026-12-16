import Q484.Crystal.TraceSlopeIntegral
import Q484.Crystal.TraceSlopeZeta

namespace Q484.Crystal
open IsLocalRing
set_option maxHeartbeats 2200000

theorem trace_slope_horizontal {A F L : Type*} [CommRing A] [IsLocalRing A]
    [Field F] [Field L] [CharZero L] {G : Type*} [AddCommGroup G]
    (i : A →+* F) (j : F →+* L) (E : WeierstrassCurve.Affine F)
    (N : ℕ) (x y : G → A) (d : G → F)
    (X Y ζ : L → L) (z t : G → L)
    (hx : ∀ P, N • P = 0 → P ≠ 0 → X (z P) = j (i (x P)) + (E.map j).b₂/12)
    (hy : ∀ P, N • P = 0 → P ≠ 0 →
      Y (z P) = 2*j (i (y P)) + (E.map j).a₁*j (i (x P)) + (E.map j).a₃)
    (hd : ∀ P, N • P = 0 → P ≠ 0 → j (d P) = t P - ζ (z P) - (E.map j).a₁/2)
    (lattice : ∀ P Q, N • P = 0 → N • Q = 0 → P ≠ 0 → Q ≠ 0 →
      X (z P) ≠ X (z Q) →
      j (d (P+Q)) = t P + t Q - ζ (z P + z Q) - (E.map j).a₁/2)
    (zeta : ∀ P Q, N • P = 0 → N • Q = 0 → P ≠ 0 → Q ≠ 0 →
      X (z P) ≠ X (z Q) →
      ζ (z P + z Q) - ζ (z P) - ζ (z Q) = (Y (z P)-Y (z Q))/(2*(X (z P)-X (z Q)))) :
    ∀ P Q, N • P = 0 → N • Q = 0 → P ≠ 0 → Q ≠ 0 →
      residue A (x P) ≠ residue A (x Q) →
      d (P+Q) = d P + d Q - (i (y P)-i (y Q))/(i (x P)-i (x Q)) := by
  intro P Q hP hQ nP nQ sep
  have hunit : IsUnit (x P - x Q) := (residue_ne_zero_iff_isUnit _).mp
    (by rw [map_sub]; exact sub_ne_zero.mpr sep)
  have hne : i (x P) ≠ i (x Q) := sub_ne_zero.mp (by rw [← map_sub]; exact (hunit.map i).ne_zero)
  have hX : X (z P) ≠ X (z Q) := by
    rw [hx P hP nP,hx Q hQ nQ]
    exact fun h => j.injective.ne hne (add_right_cancel h)
  apply trace_slope_zeta_map E j _ _ _ _ _ _ _ hne
  rw [hd P hP nP,hd Q hQ nQ,lattice P Q hP hQ nP nQ hX]
  exact trace_slope_rep_of_functions (E.map j) X Y ζ (z P) (z Q) (t P) (t Q)
    _ _ _ _ (hx P hP nP) (hx Q hQ nQ) (hy P hP nP) (hy Q hQ nQ)
    (zeta P Q hP hQ nP nQ hX)

end Q484.Crystal

