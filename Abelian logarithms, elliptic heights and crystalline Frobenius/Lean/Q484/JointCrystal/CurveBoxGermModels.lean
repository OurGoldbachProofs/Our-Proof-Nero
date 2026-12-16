import Q484.JointCrystal.CurveBoxSigmaModels
import Q484.JointCrystal.CurveBoxGermVector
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
theorem germModels [IsAlgClosed K] (B : PowerSeries K) (a : K) {M R : ℝ}
    (h₂ : W.a₂ = 0) (hg₂ : D.g₂ = -4 * W.a₄) (hg₃ : D.g₃ = -4 * W.a₆)
    (hb : constantCoeff B = 1)
    (hdb : constantCoeff (derivative B) = 0) (hc : sigmaCurv B = -(v+C a)*B^2)
    (hσ : ∀ n, ‖coeff n (X*B)‖ ≤ M*R^n) (hR : 0 ≤ R)
    (ha₄ : ‖W.a₄‖ ≤ 1) (ha₆ : ‖W.a₆‖ ≤ 1)
    (basis : ∀ N : ℕ, 0 < N → N.Coprime p → Q484.Height.killedBy N W.Point ≃+ ZMod N × ZMod N)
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
  obtain ⟨U,_,inf,_,l,inj,_⟩ := curveBoxSigmaBase p W h₁ h₃ d zero_lt_one
  let _ : Infinite W.Point := Infinite.of_injective l inj
  obtain ⟨G,inst,π,κ,b,ki,sur,ker,vert,law,_⟩ := curveBoxGermVector W h₁ h₂ h₃
  exact D.sigmaModels p d h₁ h₃ ht hX hY B a h₂ hg₂ hg₃ hb hdb hc hσ hR ha₄ ha₆
    basis b π κ ki sur (fun t => (ker _).mpr ⟨t,rfl⟩) (fun x => (ker x).mp)
    (fun x _ => vert x) law hr hr₁ hfac

end Q484.JointCrystal.CurveBoxShort

