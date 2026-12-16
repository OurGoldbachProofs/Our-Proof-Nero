import Q484.JointCrystal.CurveBoxActualSection
import Q484.JointCrystal.CurveBoxRegularMultiplier
import Q484.JointCrystal.CurveBoxMarkedGerm
import Q484.JointCrystal.CurveBoxShortSection
import Q484.JointCrystal.CurveBoxShortRadius

namespace Q484.JointCrystal
open Filter Topology Q484.Crystal Q484.Height Q484.HeightGrid Q484.Signed PowerSeries
set_option maxHeartbeats 3800000

theorem curveBoxRegularSection {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    {v : PowerSeries K} (d : SigmaFormalChart W v)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (ha : ‖W.a₄‖ ≤ 1) (hb : ‖W.a₆‖ ≤ 1) :
    ∃ S ∈ 𝓝[≠] (0 : K), ∀ (N : ℕ) [NeZero N], 3 ≤ N → ‖(N : K)‖ = 1 →
      Nat.card {P : W.Point // N • P = 0} = N^2 →
      Nat.card {P : W.Point // (2*N) • P = 0} = (2*N)^2 →
      ∃ D : CurveBoxShort K (killedBy N W.Point),
        D.x = (fun u => affineCoords W u.val false) ∧
        D.y = (fun u => 2*affineCoords W u.val true) ∧
        D.m = (fun u v => curveBoxSlope W u.val v.val) ∧
        hParameter D.X₀ D.Y₀ = d.t ∧ D.X₀*d.w = X^2*d.t ∧ D.Y₀*d.w = X^3 ∧
        ∀ {I J E : Type} [Fintype I] [DecidableEq I] [AddCommGroup E]
          (_ : killedBy N W.Point ≃+ ZMod N × ZMod N)
          (ι : (J → Additive Kˣ) →+ E) (π : E →+ (I → W.Point)),
          (∀ y, π y = 0 ↔ ∃ z, ι z = y) → Function.Surjective π →
          ∀ (coord : I → E → J → K) (active : J → I) (t : J → K),
          (∀ j, t j ∈ S) → ∀ (c : J → W.Point → W.Point → K),
          (∀ j (U : killedBy N W.Point), U ≠ 0 →
            CurveBoxRegularFrame U.val (d.germPoint (t j)) (hValue d.t (t j)) d.germPoint (c j U.val)) →
          (∀ i (x : killedBy N W.Point), x ≠ 0 → ∀ y, π y = Pi.single i x.val →
            ∀ j, coord i y j ≠ 0) →
          (∀ i (x : killedBy N W.Point), x ≠ 0 → ∀ y, π y = Pi.single i x.val →
            ∀ a j, coord i (y + ι a) j = coord i y j * ((a j).toMul : K)) →
          (∀ i (x y : killedBy N W.Point), x ≠ 0 → y ≠ 0 → x ≠ y → x ≠ -y →
            ∀ u w : E, π u = Pi.single i x.val → π w = Pi.single i y.val → ∀ j,
            coord i (u + w) j = coord i u j * coord i w j *
              (if active j = i then c j y.val x.val else 1)) →
          ∃ s : I → killedBy N W.Point →+ E,
            (∀ i x, π (s i x) = Pi.single i x.val) ∧
            (∀ i x, x ≠ 0 → ∀ j, coord i (s i x) j = if active j = i then
              hValue (hSection (D.X₀*D.Y₀⁻¹) (D.a x) (D.b x)) (t j) else 1) ∧
            ∀ y, torsionProjection N π (curveBoxSectionSum N s y) = y := by
  obtain ⟨C,hC,build⟩ := curveBoxActualSection p W d h₁ h₂ h₃ ha hb
  let S := {u : K | u ≠ 0 ∧ C * ‖u‖ < 1 ∧ d.germPoint u ≠ 0 ∧
    affineCoords W (d.germPoint u) false = hValue d.t u / hValue d.w u ∧
    affineCoords W (d.germPoint u) true = -1 / hValue d.w u}
  have small : ∀ᶠ u : K in 𝓝 0, C * ‖u‖ < 1 :=
    (continuousAt_const.mul continuousAt_id.norm).eventually (gt_mem_nhds (by simp))
  have ball : S ∈ 𝓝[≠] (0 : K) := by
    filter_upwards [curveBoxMarkedGerm p d h₁ h₃,small.filter_mono nhdsWithin_le_nhds,
      show ∀ᶠ u : K in 𝓝[≠] 0, u ≠ 0 from self_mem_nhdsWithin] with u h a b
    exact ⟨b,a,h⟩
  refine ⟨S,ball,?_⟩
  intro N inst hn hu card twice
  obtain ⟨D,hx,hy,hm,ht,hX,hY,le,sectionLaw⟩ := build N hn hu card twice
  refine ⟨D,hx,hy,hm,ht,hX,hY,?_⟩
  intro I J E i₁ i₂ i₃ β ι π hex hp coord active t ts c frame nz eq law
  apply sectionLaw β ι π hex hp coord active t (fun j => (ts j).1) (fun j => (ts j).2.1) nz eq
  intro i x y h k ne op u w a b j
  obtain ⟨nt,sm,q,qx,qy⟩ := ts j
  have bt := (mul_le_mul_of_nonneg_right le (norm_nonneg (t j))).trans_lt sm
  have mult := D.regularMultiplier p d h₁ h₂ h₃ hx hy hm ht hX hY bt nt _ q qx qy
    x y h k ne op _ (frame j y k)
  rw [law i x y h k ne op u w a b j,mult]

end Q484.JointCrystal
