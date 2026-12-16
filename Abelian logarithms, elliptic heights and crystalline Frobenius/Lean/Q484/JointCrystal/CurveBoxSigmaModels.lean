import Q484.JointCrystal.CurveBoxSigmaShift
import Q484.JointCrystal.CurveBoxMarkedSigma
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
theorem sigmaModels [IsAlgClosed K] (B : PowerSeries K) (a : K) {M R : ℝ}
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
      b (x+y) = b x + b y - curveBoxSlope W (π x) (π y))
    {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hfac : ∀ n : ℕ, r^n ≤ ‖(n.factorial : K)‖) :
    ∃ L : AddSubgroup (K × K), (L : Set (K × K)) ∈ 𝓝 0 ∧
      ∃ (l : L →+ W.Point) (M : CurveBoxShiftData D (curveBoxPrimeUnion p W.Point) L),
        (∀ z : L, l z = d.germPoint z.val.1) ∧
        (∀ z (n : ℕ), 0 < n → n • l z = 0 → l z = 0) ∧
        (∀ a z, M.x a z = affineCoords W (a.val + l z) false) ∧
        (∀ a z, M.y a z = 2*affineCoords W (a.val + l z) true) ∧
        (∀ a b z w, M.m a b z w = curveBoxSlope W (a.val+l z) (b.val+l w)) ∧
        ∃ S ∈ 𝓝[≠] (0 : K), (∀ u ∈ S, ‖hValue (X*B) u‖ = ‖u‖) ∧
          ∀ z q : L, z.val.1 ∈ S → q.val.1 ∈ S → l z ≠ -l q →
          ‖-z.val.2*q.val.1‖ₑ < (NormedSpace.expSeries K K).radius →
          ∀ x : curveBoxPrimeUnion p W.Point, x ≠ 0 →
          ∀ {E : Type} [AddCommGroup E]
            (s : curveBoxPrimeUnion p W.Point →+ E) (e : L →+ E) (c : E → K) (f : W.Point → K),
          CurveBoxRegularFrame (l z) (l q) (hValue d.t q.val.1) d.germPoint f →
          c (s x + e z) = c (s x) * c (e z) * f x.val →
          (∀ w, c (s x + e w) = hValue (D.shiftH (M.x x w) (M.y x w) (M.b x w)) q.val.1) →
          c (e z) = hValue d.t q.val.1 * hValue (X*B) (z.val.1+q.val.1) /
            (hValue (X*B) z.val.1 * hValue (X*B) q.val.1) *
            NormedSpace.exp (-(z.val.2*q.val.1)) := by
  obtain ⟨L,hL,l,M,proj,hl,hx,hy,hm,hb'⟩ := D.sigmaShift p d h₁ h₃ ht hX hY
    B a h₂ hg₂ hg₃ hb hdb hc hσ hR ha₄ ha₆ basis b π κ ki hp hk hex vertical add
  obtain ⟨S,hS,norms,read⟩ := D.markedSigma p d h₁ h₂ h₃ ht hX hY B a hb hdb hc hσ hR
    hg₂ hg₃ hr hr₁ hfac
  have tors (x : curveBoxPrimeUnion p W.Point) : ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
    obtain ⟨n,hn,_,e⟩ := x.property
    exact ⟨n,hn,Subtype.ext e⟩
  have ev := (show ∀ᶠ u in 𝓝[≠] (0 : K), u ∈ S from hS).and (curveBoxMarkedGerm p d h₁ h₃)
  refine ⟨L,hL,l,M,proj,hl,hx,hy,hm,_,ev,fun u h => norms u h.1,?_⟩
  intro z q hz hq op small x ne E _ s e c f frame law eval
  rw [proj q] at frame
  exact read _ hz.1 _ hq.1 _ small (curveBoxPrimeUnion p W.Point).subtype l
    Subtype.val_injective tors hl M hx hy x ne z q (proj q) (proj z) op
    (hb' x ne z ((proj z).trans_ne hz.2.1)) s e c f frame law eval

end Q484.JointCrystal.CurveBoxShort
