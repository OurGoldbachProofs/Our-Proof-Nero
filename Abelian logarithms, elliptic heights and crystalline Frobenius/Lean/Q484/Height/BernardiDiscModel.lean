import Q484.Height.BernardiChartQ

namespace Q484.Height
open WeierstrassCurve

theorem bernardi_curve_disc (W : WeierstrassCurve.Affine ℤ) :
    (bernardiCurve W).Δ = (W.Δ : ℚ) := by
  have h₂ : (bernardiCurve W).b₂ = (W.b₂ : ℚ) := by
    simp only [bernardiCurve,b₂]; push_cast <;> ring
  have h₄ : (bernardiCurve W).b₄ = (W.b₄ : ℚ) := by
    simp only [bernardiCurve,b₄]; push_cast <;> ring
  have h₆ : (bernardiCurve W).b₆ = (W.b₆ : ℚ) := by
    simp only [bernardiCurve,b₆]; push_cast <;> ring
  have h₈ : (bernardiCurve W).b₈ = (W.b₈ : ℚ) := by
    simp only [bernardiCurve,b₈,b₂,b₄,b₆]
    push_cast
    ring
  unfold WeierstrassCurve.Δ
  rw [h₂,h₄,h₆,h₈]
  push_cast <;> rfl

theorem bernardi_curve_elliptic (W : WeierstrassCurve.Affine ℤ) (hW : W.Δ ≠ 0)
    (K : Type*) [Field K] [CharZero K] :
    ((bernardiCurve W).map (algebraMap ℚ K)).IsElliptic := by
  constructor
  simp only [Affine.map, map_Δ, bernardi_curve_disc, map_intCast, isUnit_iff_ne_zero]
  exact_mod_cast hW

end Q484.Height
