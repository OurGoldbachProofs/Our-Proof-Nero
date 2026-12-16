import Q484.JointCrystal.CurveBoxMarkedSection
import Q484.JointCrystal.CurveBoxSigmaDisk
import Q484.JointCrystal.CurveBoxMarkedSeparation
import Q484.JointCrystal.CurveBoxShiftData
import Q484.JointCrystal.CurveBoxShiftContinuation
import Q484.JointCrystal.CurveBoxShortChord
import Q484.JointCrystal.CurveBoxShiftEvaluate
import Q484.JointCrystal.CurveBoxShortGerm
import Q484.JointCrystal.CurveBoxMarkedGerm

namespace Q484.JointCrystal.CurveBoxShort
open Q484.Crystal Q484.HeightGrid Q484.Signed PowerSeries Filter Topology
set_option maxHeartbeats 2500000

variable {K V : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K] [AddCommGroup V]
    (D : CurveBoxShort K V) (p : ℕ) [Fact p.Prime] [alg : NormedAlgebra ℚ_[p] K]
    {W : WeierstrassCurve.Affine K} [ell : W.IsElliptic]
    {v : PowerSeries K} (d : SigmaFormalChart W v)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (ht : hParameter D.X₀ D.Y₀ = d.t) (hX : D.X₀*d.w = X^2*d.t) (hY : D.Y₀*d.w = X^3)

include alg ell h₁ h₂ h₃ ht hX hY in
theorem markedSigma [IsAlgClosed K] (B : PowerSeries K) (offset : K) {C₀ R : ℝ}
    (hb : constantCoeff B = 1) (hdb : constantCoeff (derivative B) = 0)
    (hc : sigmaCurv B = -(v+C offset)*B^2)
    (hσ : ∀ n, ‖coeff n (X*B)‖ ≤ C₀*R^n) (hR : 0 ≤ R)
    (hg₂ : D.g₂ = -4 * W.a₄) (hg₃ : D.g₃ = -4 * W.a₆)
    {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hfac : ∀ n : ℕ, r^n ≤ ‖(n.factorial : K)‖) :
    ∃ S ∈ 𝓝[≠] (0 : K), (∀ z ∈ S, ‖hValue (X*B) z‖ = ‖z‖) ∧
    ∀ x ∈ S, ∀ u ∈ S, ∀ t : K, ‖-t*u‖ₑ < (NormedSpace.expSeries K K).radius →
    ∀ {A L E : Type} [AddCommGroup A] [AddCommGroup L] [AddCommGroup E]
      (T : A →+ W.Point) (l : L →+ W.Point), Function.Injective T →
    (∀ a, ∃ n : ℕ, 0 < n ∧ n • a = (0 : A)) →
    (∀ z (n : ℕ), 0 < n → n • l z = 0 → l z = 0) →
    ∀ (M : CurveBoxShiftData D A L),
    (∀ a z, M.x a z = affineCoords W (T a + l z) false) →
    (∀ a z, M.y a z = 2*affineCoords W (T a + l z) true) →
    ∀ a, a ≠ 0 → ∀ z q, l q = d.germPoint u → l z = d.germPoint x → l z ≠ -l q →
    M.b a z = M.b a 0 + (t - hValue (derivative (X*B)) x / hValue (X*B) x) -
      curveBoxSlope W (T a) (l z) →
    ∀ (s : A →+ E) (e : L →+ E) (c : E → K) (f : W.Point → K),
    CurveBoxRegularFrame (l z) (d.germPoint u) (hValue d.t u) d.germPoint f →
    c (s a + e z) = c (s a) * c (e z) * f (T a) →
    (∀ w, c (s a + e w) = hValue (D.shiftH (M.x a w) (M.y a w) (M.b a w)) u) →
    c (e z) = hValue d.t u * hValue (X*B) (x+u) / (hValue (X*B) x * hValue (X*B) u) *
      NormedSpace.exp (-(t*u)) := by
  obtain ⟨S,hS,norms,read⟩ := D.sigmaDisk p d h₁ h₃ ht hX hY B offset h₂ hg₂ hg₃ hb hdb hc hσ hR
  have small (b : ℝ) : ∀ᶠ u : K in 𝓝[≠] 0, b*‖u‖ < 1 :=
    ((continuousAt_const.mul continuousAt_id.norm).eventually
      (gt_mem_nhds (by simp)) : ∀ᶠ u : K in 𝓝 0, b*‖u‖ < 1).filter_mono nhdsWithin_le_nhds
  have ball := (show ∀ᶠ u in 𝓝[≠] (0 : K), u ∈ S from hS).and
    ((small D.B).and ((small (D.B/r/r)).and ((curveBoxMarkedGerm p d h₁ h₃).and
      (show ∀ᶠ u : K in 𝓝[≠] 0, u ≠ 0 from self_mem_nhdsWithin))))
  refine ⟨_,ball,fun z hz => norms z hz.1,?_⟩
  intro x sx u su t he A L E _ _ _ T l hi tors hl M hx hy a ha z q hq hz uq add s e c f frame law eval
  obtain ⟨ou,sm,ds,⟨hn,ex,ey⟩,nu⟩ := su
  apply read x sx.1 u ou t _ he
  have h := D.markedSection p d h₁ h₂ h₃ ht hX hY hg₂ hg₃ T l hi tors hl M hx hy
    sm nu hn ex ey hr hr₁ hfac ds a ha z q hq (hz.trans_ne sx.2.2.2.1.1) uq _ add s e c f frame law eval
  rwa [hz] at h

end Q484.JointCrystal.CurveBoxShort
