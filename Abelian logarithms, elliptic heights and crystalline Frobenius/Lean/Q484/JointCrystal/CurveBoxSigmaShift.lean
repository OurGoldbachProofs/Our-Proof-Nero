import Q484.JointCrystal.CurveBoxSigmaPlane
import Q484.JointCrystal.CurveBoxVectorPrimeBound
import Q484.JointCrystal.CurveBoxVectorTorsion
import Q484.JointCrystal.CurveBoxShiftVectorData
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
theorem sigmaShift [IsAlgClosed K] (B : PowerSeries K) (a : K) {M R : ℝ}
    (h₂ : W.a₂ = 0) (hg₂ : D.g₂ = -4 * W.a₄) (hg₃ : D.g₃ = -4 * W.a₆)
    (hb : constantCoeff B = 1)
    (hdb : constantCoeff (derivative B) = 0) (hc : sigmaCurv B = -(v+C a)*B^2)
    (hσ : ∀ n, ‖coeff n (X*B)‖ ≤ M*R^n) (hR : 0 ≤ R)
    (ha₄ : ‖W.a₄‖ ≤ 1) (ha₆ : ‖W.a₆‖ ≤ 1)
    (basis : ∀ N : ℕ, 0 < N → N.Coprime p → Q484.Height.killedBy N W.Point ≃+ ZMod N × ZMod N)
    {G : Type} [AddCommGroup G] (b : G → K) (π : G →+ W.Point) (κ : K →+ G)
    (ki : Function.Injective κ) (hp : Function.Surjective π) (hk : ∀ t, π (κ t) = 0)
    (hex : ∀ x, π x = 0 → ∃ t, κ t = x)
    (vertical : ∀ x, π x ≠ 0 → ∀ t, b (x + κ t) = b x + t)
    (add : ∀ x y, π x ≠ 0 → π y ≠ 0 →
      affineCoords W (π x) false ≠ affineCoords W (π y) false →
      b (x+y) = b x + b y - curveBoxSlope W (π x) (π y)) :
    ∃ L : AddSubgroup (K × K), (L : Set (K × K)) ∈ 𝓝 0 ∧
      ∃ (l : L →+ W.Point) (M : CurveBoxShiftData D (curveBoxPrimeUnion p W.Point) L),
        (∀ z : L, l z = d.germPoint z.val.1) ∧
        (∀ z (n : ℕ), 0 < n → n • l z = 0 → l z = 0) ∧
        (∀ a z, M.x a z = affineCoords W (a.val + l z) false) ∧
        (∀ a z, M.y a z = 2*affineCoords W (a.val + l z) true) ∧
        (∀ a b z w, M.m a b z w = curveBoxSlope W (a.val+l z) (b.val+l w)) ∧
        ∀ a, a ≠ 0 → ∀ z, l z ≠ 0 →
          M.b a z = M.b a 0 + (z.val.2 - hValue (derivative (X*B)) z.val.1 /
            hValue (X*B) z.val.1) - curveBoxSlope W a.val (l z) := by
  have tors (a : curveBoxPrimeUnion p W.Point) : ∃ n : ℕ, 0 < n ∧ n • a = 0 := by
    obtain ⟨n,hn,_,e⟩ := a.property
    exact ⟨n,hn,Subtype.ext e⟩
  have ex (x : G) : π x = 0 ↔ ∃ t, κ t = x := by
    refine ⟨hex x,?_⟩
    rintro ⟨t,rfl⟩
    exact hk t
  obtain ⟨T,lift,_⟩ := curveBoxVectorTorsion π κ ki ex hp
    (curveBoxPrimeUnion p W.Point).subtype tors
  have hi : Function.Injective (π.comp T) := by rw [lift]; exact Subtype.val_injective
  have he (x : curveBoxPrimeUnion p W.Point) : π (T x) = x.val := DFunLike.congr_fun lift x
  have bound (x : curveBoxPrimeUnion p W.Point) (hn : x ≠ 0) :
      ‖affineCoords W (π (T x)) false‖ ≤ 1 ∧ ‖b (T x)‖ ≤ 1 := by
    rw [he]
    exact curveBoxVectorPrimeBound p W h₁ h₂ h₃ ha₄ ha₆ basis π T lift b add x hn
  obtain ⟨L,hL,l,c,hv,proj,hl,zero,near⟩ := D.sigmaPlane p d h₁ h₃ ht hX hY
    B a h₂ hg₂ hg₃ hb hdb hc hσ hR b π κ ki hp hk hex vertical add
  let M := curveBoxShiftVectorData D W h₁ h₂ h₃ ha₄ ha₆ hg₂ hg₃ π b c T l hi tors hl add
    hv bound zero (fun z h => (near z h).2)
  refine ⟨L,hL,π.comp l,M,proj,hl,?_,?_,?_,?_⟩
  · intro x z
    change affineCoords W (π (T x) + π (l z)) false = _
    rw [he]
    rfl
  · intro x z
    change 2*affineCoords W (π (T x) + π (l z)) true = _
    rw [he]
    rfl
  · intro x y z w
    change curveBoxSlope W (π (T x) + π (l z)) (π (T y) + π (l w)) = _
    rw [he,he]
    rfl
  · intro x hx z hz
    change b (T x + l z) = b (T x + l 0) + _ - _
    rw [map_zero,add_zero,curveBoxShiftVectorNonvertical W π b T l hi tors hl add hx hz,
      (near z hz).1,he]
    rfl

end Q484.JointCrystal.CurveBoxShort
