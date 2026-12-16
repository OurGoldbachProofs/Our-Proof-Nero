import Q484.Signed.CMFibreImage
import Q484.Signed.SigmaBernardiInput

namespace Q484.Signed
open Q484.Crystal Q484.Height

local instance cmFibrePrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

set_option maxHeartbeats 1800000 in
theorem SigmaBernardiData.image_mem {W : WeierstrassCurve.Affine ℤ} {p : Nat.Primes}
    {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[p.val] K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [DecidableEq K] [IsAlgClosed K]
    {F : Subfield K} [IsAlgClosed F] {E' : WeierstrassCurve K} [E'.IsElliptic]
    [∀ q, TopologicalSpace (bernardiFibre W q)]
    (D : SigmaBernardiData W p K F E') (ha' : E'.a₂ ∈ F) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)
    (B : (W.map (Int.castRingHom ℚ)).Point) :
    ∀ b, affineCoords E'.toAffine (D.isog.φ (bernardiShortPoint W D.hW K B)) b ∈ F := by
  letI := bernardi_curve_elliptic W D.hW K
  have rat (x : ℚ) : (x : K) ∈ F := by
    rw [← map_ratCast F.subtype x]
    exact (x : F).property
  refine cm_fibre_image ((bernardiCurve W).map (algebraMap ℚ K)) F E'
    (by simp [bernardiCurve,WeierstrassCurve.map]) (by simp [bernardiCurve,WeierstrassCurve.map])
    (rat (bernardiCurve W).a₂) (rat (bernardiCurve W).a₄) (rat (bernardiCurve W).a₆)
    h1' h3' ha' D.isog _ ?_
  cases B with
  | zero => exact fun _ => F.zero_mem
  | some x y h =>
    rintro (_|_)
    · exact rat x
    · exact rat (y + ((W.a₁ : ℚ)*x + W.a₃)/2)

theorem cm_fibre_cross_mem {K : Type} [Field K] [DecidableEq K]
    (E : WeierstrassCurve K) (F : Subfield K) (ha : E.a₂ ∈ F)
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (P Q : E.toAffine.Point)
    (hp : ∀ b, affineCoords E.toAffine P b ∈ F)
    (hq : ∀ b, affineCoords E.toAffine Q b ∈ F)
    (hne : Q ≠ P) (hneg : Q ≠ -P) :
    ∀ b, affineCoords E.toAffine (P + Q) b ∈ F := by
  by_cases np : P = 0
  · rw [np,zero_add]
    exact hq
  by_cases nq : Q = 0
  · rw [nq,add_zero]
    exact hp
  exact cm_fibre_sum_mem E F ha h1 h3 P Q hp hq
    (trace_slope_coordinate E.toAffine P Q np nq hne hneg)

end Q484.Signed
