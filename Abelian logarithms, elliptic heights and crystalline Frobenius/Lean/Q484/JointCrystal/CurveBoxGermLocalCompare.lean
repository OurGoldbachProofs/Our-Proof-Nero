import Q484.JointCrystal.CurveBoxGermLocal
import Q484.JointCrystal.CurveBoxGermGeometric
import Q484.JointCrystal.CurveBoxGermLimitTransport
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
open Q484.Geometry CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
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
theorem germLocalCompare [IsAlgClosed K] (B : PowerSeries K) (a : K) {M R : ℝ}
    (h₂ : W.a₂ = 0) (hg₂ : D.g₂ = -4 * W.a₄) (hg₃ : D.g₃ = -4 * W.a₆)
    (hb : constantCoeff B = 1)
    (hdb : constantCoeff (derivative B) = 0) (hc : sigmaCurv B = -(v+C a)*B^2)
    (hσ : ∀ n, ‖coeff n (X*B)‖ ≤ M*R^n) (hR : 0 ≤ R)
    {A : AbelianVariety K} (E : VectorExtension A) (h : E.degree = 1)
    (eA : A.points ≃+ W.Point) (c : E.points → K) :
    let ρ := eA.toAddMonoidHom.comp (E.project (fieldSource K))
    let inclK := curveBoxGermKernel E h
    (∀ x t, ρ x ≠ 0 → c (x+inclK t) = c x+t) →
    (∀ x y, ρ x ≠ 0 → ρ y ≠ 0 →
      affineCoords W (ρ x) false ≠ affineCoords W (ρ y) false →
      c (x+y) = c x+c y-curveBoxSlope W (ρ x) (ρ y)) →
    ∃ (G : Type) (_ : AddCommGroup G) (π : G →+ W.Point) (κ : K →+ G) (b : G → K)
      (e : G ≃+ E.points), Function.Bijective (fun x => (π x,b x)) ∧
      (∀ x, ρ (e x) = π x) ∧ (∀ t, e (κ t) = inclK t) ∧
      (∀ x r, π (x+r) ≠ 0 → c (e x+e r) = b (x+r)) ∧
      ∃ L : AddSubgroup (K × K), (L : Set (K × K)) ∈ 𝓝 0 ∧
      ∃ l : L →+ G, (∀ z : L, ρ (e (l z)) = d.germPoint z.val.1) ∧
      (∀ z : L, z.val.1 = 0 → e (l z) = inclK z.val.2) ∧
      (∀ z : L, ρ (e (l z)) ≠ 0 →
        c (e (l z)) = z.val.2 - hValue (derivative (X*B)) z.val.1 / hValue (X*B) z.val.1) ∧
      ∀ z : L, Geometry.ParameterLimit (K := K) p (curveBoxGermParams ρ inclK c)
        (e (l z)) (z.val.1,z.val.2+a*z.val.1) := by
  intro ρ inclK vertical law
  obtain ⟨U,_,inf,_,j,inj,_⟩ := curveBoxSigmaBase p W h₁ h₃ d zero_lt_one
  let _ : Infinite W.Point := Infinite.of_injective j inj
  obtain ⟨G,inst,π,κ,b,ki,sur,ker,bij,vert,add,e,⟨ep,ek,ec⟩,_⟩ :=
    curveBoxGermGeometric W h₁ h₂ h₃ E h eA c vertical law
  obtain ⟨L,nh,l,base,zero,read,lim⟩ := D.germLocal p d h₁ h₃ ht hX hY B a
    h₂ hg₂ hg₃ hb hdb hc hσ hR b π κ ki sur (fun t => (ker _).mpr ⟨t,rfl⟩)
    (fun x => (ker x).mp) (fun x _ => vert x) add
  refine ⟨G,inst,π,κ,b,e,bij,ep,ek,ec,L,nh,l,fun z => (ep _).trans (base z),?_,?_,?_⟩
  · intro z hz
    rw [zero z hz,ek]
  · intro z hz
    have nz : π (l z) ≠ 0 := (ep _).symm.trans_ne hz
    have eq : c (e (l z)) = b (l z) := by simpa using ec (l z) 0 (by simpa using nz)
    exact eq.trans (read z nz)
  · intro z
    exact (curveBoxGermLimitTransport π κ b ρ inclK c ki (curveBoxGermKernel_injective E h)
      ker e ep ek ec p (l z) _).mpr (lim z)

end Q484.JointCrystal.CurveBoxShort
