import Q484.Height.BernardiChartInverse
import Q484.Height.BernardiAffineOrigin
import Q484.Height.BernardiSquareParam
import Q484.Height.BernardiChartMap

namespace Q484.Height
open Filter Topology Q484.Signed

variable (W : WeierstrassCurve.Affine ℤ) (p : ℕ) [Fact p.Prime]
    {P : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) P)

noncomputable def bernardiPointInverse (A : (W.map (Int.castRingHom ℚ)).Point) : ℚ_[p] :=
  bernardiInverseT p (bernardiChartMap (algebraMap ℚ ℚ_[p]) d)
    (-(bernardiX A : ℚ_[p])/(bernardiAffineY W A : ℚ_[p]))

theorem bernardi_point_inverse {l : Filter (W.map (Int.castRingHom ℚ)).Point}
    (origin : (∀ᶠ A in l, A ≠ 0 → bernardiY A ≠ 0) ∧
      Tendsto (fun A => (bernardiX A : ℚ_[p]) / (bernardiY A : ℚ_[p])) l (𝓝 0) ∧
      Tendsto (fun A => (bernardiY A : ℚ_[p])⁻¹) l (𝓝 0)) :
    Tendsto (bernardiPointInverse W p d) l (𝓝 0) ∧
    ∀ᶠ A in l, A ≠ 0 →
      ∃ b : ℚ_[p], b = ((bernardiY A + ((W.a₁ : ℚ)*bernardiX A + W.a₃)/2 : ℚ) : ℚ_[p]) ∧
        (bernardiAnalyticBuild (bernardiChartMap (algebraMap ℚ ℚ_[p]) d)).t
          (bernardiPointInverse W p d A)*b = -(bernardiX A : ℚ_[p]) ∧
        (bernardiAnalyticBuild (bernardiChartMap (algebraMap ℚ ℚ_[p]) d)).w
          (bernardiPointInverse W p d A)*b = -1 := by
  obtain ⟨hn,ht,hw⟩ := bernardi_affine_origin_full W p origin
  have ht' : Tendsto (fun A => -(bernardiX A : ℚ_[p])/(bernardiAffineY W A : ℚ_[p])) l (𝓝 0) := by
    simpa only [neg_div,neg_zero] using ht.neg
  have hw' : Tendsto (fun A => -1/(bernardiAffineY W A : ℚ_[p])) l (𝓝 0) := by
    simpa only [neg_div,one_div,neg_zero] using hw.neg
  obtain ⟨hz,h⟩ := bernardi_chart_inverse p (bernardiChartMap (algebraMap ℚ ℚ_[p]) d) ht' hw'
  refine ⟨hz,?_⟩
  filter_upwards [hn,h] with A hnA he ha
  have nb : (bernardiAffineY W A : ℚ_[p]) ≠ 0 := by exact_mod_cast hnA ha
  have eb : (bernardiAffineY W A : ℚ_[p]) =
      ((bernardiY A + ((W.a₁ : ℚ)*bernardiX A + W.a₃)/2 : ℚ) : ℚ_[p]) := by
    simp [bernardiAffineY,ha]
  obtain ⟨et,ew⟩ := he (bernardi_square_param p W A ha _ eb nb)
  exact ⟨_,eb,(eq_div_iff nb).mp et,(eq_div_iff nb).mp ew⟩

end Q484.Height
