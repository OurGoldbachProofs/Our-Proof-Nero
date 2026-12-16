import Q484.JointCrystal.CurveBoxGermRead
import Q484.JointCrystal.CurveBoxGermPairLimit

namespace Q484.JointCrystal.CurveBoxShort
open Q484.Crystal Q484.HeightGrid Q484.Signed PowerSeries Filter Topology
set_option maxHeartbeats 2000000

variable {K V G : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K] [AddCommGroup V] [AddCommGroup G]
    {W : WeierstrassCurve.Affine K}

theorem germLimit (D : CurveBoxShort K V) (p : ℕ) [Fact p.Prime]
    [NormedAlgebra ℚ_[p] K] [W.IsElliptic] {v : PowerSeries K} (d : SigmaFormalChart W v)
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)
    (ht : hParameter D.X₀ D.Y₀ = d.t) (hX : D.X₀*d.w = X^2*d.t) (hY : D.Y₀*d.w = X^3)
    (π : G →+ W.Point) (κ : K →+ G) (b : G → K)
    (ki : Function.Injective κ) (hk : ∀ t, π (κ t) = 0)
    (L : AddSubgroup (K × K)) (l : L →+ G) (ζ : K → K)
    (proj : ∀ z : L, π (l z) = d.germPoint z.val.1)
    (zero : ∀ z : L, z.val.1 = 0 → l z = κ z.val.2)
    (near : ∀ z : L, π (l z) ≠ 0 → b (l z) = z.val.2 - ζ z.val.1)
    (a : K) (hc : ‖(p : K)‖ < 1)
    (base : Tendsto (fun t => hValue d.t t/t) (𝓝[≠] 0) (𝓝 1))
    (zeta : Tendsto (fun t => (ζ t-t⁻¹)/t) (𝓝[≠] 0) (𝓝 (-a)))
    (vertical : Tendsto (fun t => (affineCoords W (d.germPoint t) true /
      affineCoords W (d.germPoint t) false + t⁻¹)/t) (𝓝[≠] 0) (𝓝 0))
    (z : L) : Geometry.ParameterLimit (K := K) p (curveBoxGermParams π κ b)
      (l z) (z.val.1,z.val.2+a*z.val.1) := by
  have e := D.germRead p d h₁ h₃ ht hX hY π κ b ki hk L l ζ proj zero near
  have nz : ∀ᶠ t : K in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  refine curveBoxGermPairLimit p (Fact.out : p.Prime).pos hc L l _
    (fun t => if t = 0 then 0 else hValue d.t t)
    (fun t => if t = 0 then 0 else -(ζ t-t⁻¹) -
      (affineCoords W (d.germPoint t) true / affineCoords W (d.germPoint t) false+t⁻¹))
    a (by simp) (by simp) ?_ ?_ e z
  · apply base.congr'
    filter_upwards [nz] with t nt
    rw [ite_eq_right nt]
  · have h := zeta.neg.sub vertical
    rw [neg_neg,sub_zero] at h
    apply h.congr'
    filter_upwards [nz] with t nt
    simp only [ite_eq_right nt,sub_div,neg_div]

end Q484.JointCrystal.CurveBoxShort

