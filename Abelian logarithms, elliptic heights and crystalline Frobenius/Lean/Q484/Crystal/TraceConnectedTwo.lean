import Q484.Crystal.TraceConnectedKernel
import Q484.Crystal.TraceCharTwo
import Q484.Crystal.TraceDualFormal

namespace Q484.Crystal
open PowerSeries

theorem trace_connected_two {L R G : Type*} [Field L] [DecidableEq L] [CharP L 2]
    [CommRing R] [AddCommGroup G] (E : WeierstrassCurve.Affine L) [E.IsElliptic]
    (red : G →+ E.Point) (β δ : AddMonoid.End G)
    (b d : AddMonoid.End E.Point) (t : ℤ) (sum : b + d = (t : AddMonoid.End E.Point))
    (odd : Odd t) [Finite d.ker] (even : Even (Nat.card d.ker))
    (compat : ∀ x, red (β x) = b (red x))
    (f : PowerSeries L) (hf : constantCoeff f = 0) (unit : IsUnit (coeff 1 f))
    (coord : ∀ y : G, red y = 0 → ∃ ev : PowerSeries L →+* R,
      (ev X = 0 → y = 0) ∧ (δ y = 0 → ev f = 0))
    (a m : ℕ) (degree : ∀ x, δ (β x) = (2^a*m : ℕ) • x)
    (x : G) (torsion : (2^a : ℕ) • x = 0) : β x = 0 ↔ red x = 0 := by
  obtain ⟨fin,small⟩ := trace_char_two E
  refine trace_connected_kernel red β δ b d t sum odd even small compat ?_ a m degree x torsion
  intro y hy hδ
  obtain ⟨ev,hx,he⟩ := coord y hy
  exact hx (trace_dual_formal f hf unit ev (he hδ))

end Q484.Crystal
