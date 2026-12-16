import Q484.CrystalFull.TransportActionDet
import Q484.CrystalFull.TransportCancel
import Q484.CrystalFull.TransportReference

namespace Q484.Crystal
open MvPowerSeries
universe u
variable {R σ : Type u} [CommRing R] [IsDomain R] [CharZero R]
    {p r : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
    [IsAdicComplete (Ideal.span {(p:MvPowerSeries σ R)}) (MvPowerSeries σ R)]
set_option maxHeartbeats 7000000

theorem transport_reference_det
    (A : WeierstrassCurve.Affine (MvPowerSeries σ R)) [A.IsElliptic]
    (hq : 1 < p^r) (hc : ∀ x : R, x^(p^r)-x ∈ Ideal.span {(p:R)})
    (hu : ¬ IsUnit (p:MvPowerSeries σ R)) (hx : ¬ IsUnit (p:R)) :
    let h := trace_transport_power_related A r hq hc
    ((h.matrix hu).map constantCoeff).det = ((p^r:ℕ):R) := by
  intro h
  let B := A.map constantCoeff
  have eq : (A.map (expand (p^r) (by omega)).toRingHom).map constantCoeff = B := by
    have e : (constantCoeff : MvPowerSeries σ R →+* R).comp
        (expand (p^r) (by omega)).toRingHom = constantCoeff :=
      RingHom.ext (fun x => constantCoeff_expand (p^r) (by omega) x)
    exact congrArg (fun f : MvPowerSeries σ R →+* R => A.map f) e
  obtain ⟨k,hk⟩ := h.specialize hu constantCoeff hx B eq
  rw [hk,Nat.cast_pow]
  apply transport_cancel_pole k hx
  intro n P
  have e := transport_action_det_three _ (trace_transport_matrix_nil R p n) P
  rw [Nat.cast_pow] at e
  exact e

end Q484.Crystal
