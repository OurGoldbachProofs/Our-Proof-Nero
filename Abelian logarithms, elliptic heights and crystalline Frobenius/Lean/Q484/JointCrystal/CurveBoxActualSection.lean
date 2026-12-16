import Q484.JointCrystal.CurveBoxShortActual
import Q484.JointCrystal.CurveBoxShortSection
import Q484.JointCrystal.CurveBoxShortRadius

namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.HeightGrid Q484.Signed PowerSeries
set_option maxHeartbeats 3800000

theorem curveBoxActualSection {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    {v : PowerSeries K} (d : SigmaFormalChart W v)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (ha : ‖W.a₄‖ ≤ 1) (hb : ‖W.a₆‖ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], 3 ≤ N → ‖(N : K)‖ = 1 →
      Nat.card {P : W.Point // N • P = 0} = N^2 →
      Nat.card {P : W.Point // (2*N) • P = 0} = (2*N)^2 →
      ∃ D : CurveBoxShort K (killedBy N W.Point),
        D.x = (fun u => affineCoords W u.val false) ∧
        D.y = (fun u => 2*affineCoords W u.val true) ∧
        D.m = (fun u v => curveBoxSlope W u.val v.val) ∧
        hParameter D.X₀ D.Y₀ = d.t ∧ D.X₀*d.w = X^2*d.t ∧ D.Y₀*d.w = X^3 ∧ D.B ≤ C ∧
        ∀ {I J E : Type} [Fintype I] [DecidableEq I] [AddCommGroup E]
          (_ : killedBy N W.Point ≃+ ZMod N × ZMod N)
          (ι : (J → Additive Kˣ) →+ E) (π : E →+ (I → W.Point)),
          (∀ y, π y = 0 ↔ ∃ z, ι z = y) → Function.Surjective π →
          ∀ (coord : I → E → J → K) (active : J → I) (t : J → K),
          (∀ j, t j ≠ 0) → (∀ j, C*‖t j‖ < 1) →
          (∀ i (x : killedBy N W.Point), x ≠ 0 → ∀ y, π y = Pi.single i x.val →
            ∀ j, coord i y j ≠ 0) →
          (∀ i (x : killedBy N W.Point), x ≠ 0 → ∀ y, π y = Pi.single i x.val →
            ∀ a j, coord i (y + ι a) j = coord i y j * ((a j).toMul : K)) →
          (∀ i (x y : killedBy N W.Point), x ≠ 0 → y ≠ 0 → x ≠ y → x ≠ -y →
            ∀ u w : E, π u = Pi.single i x.val → π w = Pi.single i y.val → ∀ j,
            coord i (u + w) j = coord i u j * coord i w j *
              (if active j = i then D.multiplier (t j) x y else 1)) →
          ∃ s : I → killedBy N W.Point →+ E,
            (∀ i x, π (s i x) = Pi.single i x.val) ∧
            (∀ i x, x ≠ 0 → ∀ j, coord i (s i x) j = if active j = i then
              hValue (hSection (D.X₀*D.Y₀⁻¹) (D.a x) (D.b x)) (t j) else 1) ∧
            ∀ y, torsionProjection N π (curveBoxSectionSum N s y) = y := by
  obtain ⟨B,hB,build⟩ := curveBoxShortActual p W d h₁ h₂ h₃ ha hb
  obtain ⟨r,hr,hr₁,hfac⟩ := curveBoxShortRadius p K
  have hB' := zero_lt_one.trans_le hB
  refine ⟨2*(B/r/r),by positivity,?_⟩
  intro N inst hn hu card twice
  obtain ⟨D,x,y,m,ht,hX,hY,bound⟩ := build N (by omega) hu card twice
  have le : B ≤ B/r := (le_div_iff₀ hr).mpr (mul_le_of_le_one_right hB'.le hr₁)
  have le' : B/r ≤ B/r/r := (le_div_iff₀ hr).mpr (mul_le_of_le_one_right (by positivity) hr₁)
  refine ⟨D,x,y,m,ht,hX,hY,bound.le.trans ((le.trans le').trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))),?_⟩
  intro I J E i₁ i₂ i₃ β ι π hex hp coord active t nt small nz eq law
  exact curveBoxShortSection N hn β ι π hex hp coord active D t r hr hr₁ hfac nt
    (by rw [bound]; exact small) nz eq law

end Q484.JointCrystal

