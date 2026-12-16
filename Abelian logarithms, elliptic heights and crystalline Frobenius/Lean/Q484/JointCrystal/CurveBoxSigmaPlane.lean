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
theorem sigmaPlane [IsAlgClosed K] (B : PowerSeries K) (a : K) {M R : ℝ}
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
      ∃ (l : L →+ G) (verticalCoord : G → K),
        (∀ u v, π u ≠ 0 → π v = 0 → b (u+v) = b u + verticalCoord v) ∧
        (∀ z : L, π (l z) = d.germPoint z.val.1) ∧
        (∀ z (n : ℕ), 0 < n → n • π (l z) = 0 → π (l z) = 0) ∧
        (∀ z, π (l z) = 0 → ‖verticalCoord (l z)‖ ≤ 1) ∧
        ∀ z, π (l z) ≠ 0 →
          b (l z) = z.val.2 - hValue (derivative (X*B)) z.val.1 / hValue (X*B) z.val.1 ∧
          1 < ‖affineCoords W (π (l z)) false‖ ∧
          ‖b (l z) - affineCoords W (π (l z)) true / affineCoords W (π (l z)) false‖ ≤ 1 := by
  obtain ⟨U,hu,j,inj,proj,near⟩ := D.sigmaVector p d h₁ h₃ ht hX hY B a h₂ hg₂ hg₃
    hb hdb hc hσ hR b π κ hp hk hex vertical add
  obtain ⟨L,hL,h,hs,l,hl⟩ := curveBoxVectorDiskMap U hu j κ
  obtain ⟨c,ck,cv⟩ := curveBoxVectorVertical π κ b ki hex vertical
  let f := fun z : L => (⟨z.val.1,h z⟩ : U)
  have eq (z : L) : π (l z) = (π.comp j) (f z) := by
    rw [hl,map_add,hk,add_zero]
    rfl
  refine ⟨L,hL,l,c,cv,fun z => (eq z).trans (proj _),?_,?_,?_⟩
  · intro z n hn he
    rw [eq,← map_nsmul] at he
    have e := inj (he.trans (map_zero (π.comp j)).symm)
    have e' := congrArg (fun x : U => (x : K)) e
    change n • ((f z : U) : K) = 0 at e'
    rw [nsmul_eq_mul] at e'
    have zero : f z = 0 := Subtype.ext ((mul_eq_zero.mp e').resolve_left (Nat.cast_ne_zero.mpr hn.ne'))
    rw [eq,zero,map_zero]
  · intro z hz
    have e := inj ((eq z).symm.trans (hz.trans (map_zero (π.comp j)).symm))
    rw [hl,show (⟨z.val.1,h z⟩ : U) = 0 from e,map_zero,zero_add,ck]
    exact hs z
  · intro z hz
    have e := near (f z) ((eq z).symm.trans_ne hz)
    rw [eq,hl]
    exact ⟨(e.2 z.val.2).1,e.1,(e.2 z.val.2).2 (hs z)⟩

end Q484.JointCrystal.CurveBoxShort
