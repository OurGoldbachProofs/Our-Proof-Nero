import Q484.JointCrystal.CurveBoxGermRead
import Q484.Geometry.Limit

namespace Q484.JointCrystal
open Q484.Geometry
set_option maxHeartbeats 1400000

variable {K G H : Type} [NontriviallyNormedField K] [CharZero K] [DecidableEq K]
    [AddCommGroup G] [AddCommGroup H] {W : WeierstrassCurve.Affine K}
    (π : G →+ W.Point) (κ : K →+ G) (b : G → K)
    (ρ : H →+ W.Point) (j : K →+ H) (c : H → K)
    (ki : Function.Injective κ) (ji : Function.Injective j)
    (ker : ∀ x, π x = 0 ↔ ∃ t, κ t = x)
    (e : G ≃+ H) (ep : ∀ x, ρ (e x) = π x) (ek : ∀ t, e (κ t) = j t)
    (ec : ∀ x r, π (x+r) ≠ 0 → c (e x+e r) = b (x+r))

include ki ji ker ep ek ec in
theorem curveBoxGermParamsTransport (x : G) :
    curveBoxGermParams ρ j c (e x) = curveBoxGermParams π κ b x := by
  classical
  unfold curveBoxGermParams
  rw [ep]
  by_cases hx : π x = 0
  · rw [ite_eq_left hx,ite_eq_left hx]
    obtain ⟨t,rfl⟩ := (ker x).mp hx
    rw [ek,Function.leftInverse_invFun ji _,Function.leftInverse_invFun ki _]
  · have h : c (e x) = b x := by simpa using ec x 0 (by simpa using hx)
    rw [ite_eq_right hx,ite_eq_right hx,h]

include ki ji ker ep ek ec in
theorem curveBoxGermLimitTransport (p : ℕ) (x : G) (v : K × K) :
    ParameterLimit (K := K) p (curveBoxGermParams ρ j c) (e x) v ↔
    ParameterLimit (K := K) p (curveBoxGermParams π κ b) x v := by
  unfold ParameterLimit
  simp only [← map_nsmul,curveBoxGermParamsTransport π κ b ρ j c ki ji ker e ep ek ec]

end Q484.JointCrystal
