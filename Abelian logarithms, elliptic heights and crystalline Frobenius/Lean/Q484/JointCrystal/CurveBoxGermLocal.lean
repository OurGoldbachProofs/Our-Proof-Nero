import Q484.JointCrystal.CurveBoxGermLimit
import Q484.JointCrystal.CurveBoxGermBaseLimit
import Q484.JointCrystal.CurveBoxGermVerticalLimit
import Q484.JointCrystal.CurveBoxGermZetaLimit
import Q484.JointCrystal.CurveBoxSigmaVector
import Q484.JointCrystal.CurveBoxVectorDiskMap
import Q484.JointCrystal.CurveBoxVectorVertical
import Q484.JointCrystal.CurveBoxSigmaBase
import Q484.JointCrystal.CurveBoxSigmaLift
import Q484.JointCrystal.CurveBoxSigmaNear
import Q484.JointCrystal.CurveBoxSigmaReadout
import Q484.JointCrystal.CurveBoxSigmaSum
import Q484.JointCrystal.CurveBoxSigmaNeighborhood
import Q484.JointCrystal.CurveBoxSigmaNorm
import Q484.JointCrystal.CurveBoxSigmaFormalValue
import Q484.JointCrystal.CurveBoxShortChord
import Q484.JointCrystal.CurveBoxSigmaChord
import Q484.JointCrystal.CurveBoxSigmaTaylor

namespace Q484.JointCrystal.CurveBoxShort
open Q484.Crystal Q484.HeightGrid Q484.Signed PowerSeries Filter Topology
set_option maxHeartbeats 3600000

variable {K V : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K] [AddCommGroup V]
    (D : CurveBoxShort K V) (p : ℕ) [Fact p.Prime] [alg : NormedAlgebra ℚ_[p] K]
    {W : WeierstrassCurve.Affine K} [ell : W.IsElliptic]
    {v : PowerSeries K} (d : SigmaFormalChart W v)
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)
    (ht : hParameter D.X₀ D.Y₀ = d.t) (hX : D.X₀*d.w = X^2*d.t) (hY : D.Y₀*d.w = X^3)

include alg ell h₁ h₃ ht hX hY in
theorem germLocal [IsAlgClosed K] (B : PowerSeries K) (a : K) {M R : ℝ}
    (h₂ : W.a₂ = 0) (hg₂ : D.g₂ = -4 * W.a₄) (hg₃ : D.g₃ = -4 * W.a₆)
    (hb : constantCoeff B = 1)
    (hdb : constantCoeff (derivative B) = 0) (hc : sigmaCurv B = -(v+C a)*B^2)
    (hσ : ∀ n, ‖coeff n (X*B)‖ ≤ M*R^n) (hR : 0 ≤ R)
    {G : Type} [AddCommGroup G] (b : G → K) (π : G →+ W.Point) (κ : K →+ G)
    (ki : Function.Injective κ) (hp : Function.Surjective π) (hk : ∀ t, π (κ t) = 0)
    (hex : ∀ x, π x = 0 → ∃ t, κ t = x)
    (vertical : ∀ x, π x ≠ 0 → ∀ t, b (x + κ t) = b x + t)
    (add : ∀ x y, π x ≠ 0 → π y ≠ 0 →
      affineCoords W (π x) false ≠ affineCoords W (π y) false →
      b (x+y) = b x + b y - curveBoxSlope W (π x) (π y)) :
    ∃ L : AddSubgroup (K × K), (L : Set (K × K)) ∈ 𝓝 0 ∧
      ∃ l : L →+ G, (∀ z : L, π (l z) = d.germPoint z.val.1) ∧
      (∀ z : L, z.val.1 = 0 → l z = κ z.val.2) ∧
      (∀ z : L, π (l z) ≠ 0 →
        b (l z) = z.val.2 - hValue (derivative (X*B)) z.val.1 / hValue (X*B) z.val.1) ∧
      ∀ z : L, Geometry.ParameterLimit (K := K) p (curveBoxGermParams π κ b)
        (l z) (z.val.1,z.val.2+a*z.val.1) := by
  obtain ⟨U,hu,j,_,proj,near⟩ := D.sigmaVector p d h₁ h₃ ht hX hY B a h₂ hg₂ hg₃
    hb hdb hc hσ hR b π κ hp hk hex vertical add
  obtain ⟨L,hL,h,_,l,hl⟩ := curveBoxVectorDiskMap U hu j κ
  have e (z : L) : π (l z) = π (j ⟨z.val.1,h z⟩) := by rw [hl,map_add,hk,add_zero]
  have base (z : L) : π (l z) = d.germPoint z.val.1 := (e z).trans (proj _)
  have zero (z : L) (hz : z.val.1 = 0) : l z = κ z.val.2 := by
    rw [hl,show (⟨z.val.1,h z⟩ : U) = 0 from Subtype.ext hz,map_zero,zero_add]
  have read (z : L) (hz : π (l z) ≠ 0) :
      b (l z) = z.val.2 - hValue (derivative (X*B)) z.val.1 / hValue (X*B) z.val.1 := by
    rw [e] at hz
    rw [hl]
    exact ((near _ hz).2 _).1
  have small : ‖(p : K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K) p,norm_algebraMap']
    exact Padic.norm_p_lt_one
  have hv := D.germDerivative.2.1
  rw [D.sigmaCoordinate d hX,map_add] at hv
  have shift : coeff 2 (X^2*v) = constantCoeff v := by
    change coeff (0+2) (X^2*v) = constantCoeff v
    rw [coeff_X_pow_mul,coeff_zero_eq_constantCoeff]
  have hv0 : constantCoeff v = 0 := by simpa [shift] using hv
  refine ⟨L,hL,l,base,zero,read,?_⟩
  exact D.germLimit p d h₁ h₃ ht hX hY π κ b ki hk L l
    (fun t => hValue (derivative (X*B)) t / hValue (X*B) t) base zero read a small
    (curveBoxGermBaseLimit p d) (curveBoxGermZetaLimit hb hdb hc hv0 hσ hR)
    (D.germVerticalLimit p d h₁ h₃ ht hX hY)

end Q484.JointCrystal.CurveBoxShort
