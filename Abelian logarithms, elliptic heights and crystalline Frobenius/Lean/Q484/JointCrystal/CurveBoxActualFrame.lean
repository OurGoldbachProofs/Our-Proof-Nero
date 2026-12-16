import Q484.JointCrystal.CurveBoxFrameOrigin
import Q484.JointCrystal.CurveBoxTestRatio
import Q484.JointCrystal.CurveBoxShortGerm

namespace Q484.JointCrystal
open Q484.Crystal Q484.Signed Q484.HeightGrid Filter Topology
set_option maxHeartbeats 3200000

noncomputable def curveBoxSectionFactor {K : Type*} [Field K] [DecidableEq K]
    {W : WeierstrassCurve.Affine K} (U Q : W.Point) (e : CurveBoxSectionIso U Q) :
    W.FunctionField := (curveBoxSectionScalar U Q e).choose

theorem CurveBoxShort.actualFrame {K V : Type} [NontriviallyNormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [DecidableEq K] [AddCommGroup V]
    (D : CurveBoxShort K V) (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {W : WeierstrassCurve.Affine K} [W.IsElliptic]
    {v : PowerSeries K} (d : SigmaFormalChart W v)
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)
    (ht : hParameter D.X₀ D.Y₀ = d.t)
    (hX : D.X₀*d.w = PowerSeries.X^2*d.t) (hY : D.Y₀*d.w = PowerSeries.X^3)
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {M : Submonoid R} [IsLocalization M S]
    (π : MvPolynomial Bool K →+* R) (hs : Function.Surjective π)
    (φ : R →+* K) (hφ : ∀ b : M, φ b ≠ 0) (h0 : ∀ f, φ (π f) = MvPolynomial.eval 0 f)
    (ρ : S →+* W.FunctionField)
    (hρ : ∀ f, ρ (algebraMap R S (π f)) = MvPolynomial.aeval (curveBoxOriginCoords W) f)
    (u : S) (hu : curveBoxOriginValue φ hφ u = 1)
    (U Q : W.Point) (q : K) (e : CurveBoxSectionIso U Q)
    (reg : algebraMap K W.FunctionField q * curveBoxSectionFactor U Q e =
      curveBoxOriginCoords W false * ρ u) :
    CurveBoxRegularFrame U Q q d.germPoint (curveBoxTestRatio U Q e) := by
  refine curveBoxFrameOrigin π hs φ hφ h0 ρ hρ u hu h₁ h₃ U Q q d.germPoint _
    e (curveBoxTestRatioLaw U Q e) (curveBoxSectionFactor U Q e)
    (curveBoxSectionScalar U Q e).choose_spec.1 reg ?_
  obtain ⟨nt,nx,ny,tx,_⟩ := D.shortGerm p d h₁ h₃ ht hX hY
  filter_upwards [nt,ny,curveBoxSlopeAvoid W d.germPoint nx tx U,
    curveBoxSlopeAvoid W d.germPoint nx tx Q] with t n y a b
  exact ⟨n,right_ne_zero_of_mul y,a,b⟩

end Q484.JointCrystal
