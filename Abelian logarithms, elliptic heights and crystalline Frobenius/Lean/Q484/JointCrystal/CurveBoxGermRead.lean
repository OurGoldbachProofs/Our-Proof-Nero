import Q484.JointCrystal.CurveBoxSigmaPlane

namespace Q484.JointCrystal
open Q484.Crystal Q484.HeightGrid Q484.Signed PowerSeries Filter Topology
set_option maxHeartbeats 1800000

variable {K V G : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K] [AddCommGroup V] [AddCommGroup G]
    {W : WeierstrassCurve.Affine K}

noncomputable def curveBoxGermParams (π : G →+ W.Point) (κ : K →+ G) (b : G → K)
    (u : G) : K × K := by
  classical
  exact if π u = 0 then (0,Function.invFun κ u) else
    (-2*affineCoords W (π u) false / (2*affineCoords W (π u) true),
      b u - affineCoords W (π u) true / affineCoords W (π u) false)

theorem CurveBoxShort.germRead (D : CurveBoxShort K V) (p : ℕ) [Fact p.Prime]
    [NormedAlgebra ℚ_[p] K] [W.IsElliptic] {v : PowerSeries K} (d : SigmaFormalChart W v)
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)
    (ht : hParameter D.X₀ D.Y₀ = d.t) (hX : D.X₀*d.w = X^2*d.t) (hY : D.Y₀*d.w = X^3)
    (π : G →+ W.Point) (κ : K →+ G) (b : G → K)
    (ki : Function.Injective κ) (hk : ∀ t, π (κ t) = 0)
    (L : AddSubgroup (K × K)) (l : L →+ G) (ζ : K → K)
    (proj : ∀ z : L, π (l z) = d.germPoint z.val.1)
    (zero : ∀ z : L, z.val.1 = 0 → l z = κ z.val.2)
    (near : ∀ z : L, π (l z) ≠ 0 → b (l z) = z.val.2 - ζ z.val.1) :
    ∀ᶠ t : K in 𝓝 0, ∀ z : L, z.val.1 = t →
      curveBoxGermParams π κ b (l z) =
        (if t = 0 then 0 else hValue d.t t,
         z.val.2 + (if t = 0 then 0 else -(ζ t - t⁻¹) -
           (affineCoords W (d.germPoint t) true / affineCoords W (d.germPoint t) false + t⁻¹))) := by
  classical
  filter_upwards [eventually_nhdsWithin_iff.mp (D.shortGermCoords p d h₁ h₃ ht hX hY)]
    with t coords
  intro z hz
  by_cases e : t = 0
  · rw [zero z (hz.trans e),curveBoxGermParams,ite_eq_left (hk _),Function.leftInverse_invFun ki _,
      ite_eq_left e,ite_eq_left e,add_zero]
  obtain ⟨nz,_,_,_,_,eq⟩ := coords e
  have ne : π (l z) ≠ 0 := by rw [proj,hz]; exact nz
  rw [curveBoxGermParams,ite_eq_right ne,near z ne,proj,hz,ite_eq_right e,ite_eq_right e,eq]
  refine Prod.ext rfl ?_
  dsimp
  abel

end Q484.JointCrystal

