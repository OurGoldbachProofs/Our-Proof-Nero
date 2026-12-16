import Q484.FourierCut.AxisBase

namespace Q484.FourierCut
noncomputable section

variable {d : ℕ} {r : ℝ} {F : (Fin d → ℝ) → ℂ}

private theorem continuous_axis_slice (hF : Continuous F) (i : Fin d) (x : Fin d → ℝ) :
    Continuous (fun t => F (x + Pi.single i t)) := by
  exact hF.comp (continuous_const.add (axisSingle_continuous i) :
    Continuous (fun t : ℝ => x + Pi.single i t))

theorem axesAvg_contDiff (hF : Continuous F) (hr : 0 < r) (q : ℕ)
    {l : List (Fin d)} {i : Fin d} (hi : i ∈ l) (x : Fin d → ℝ) :
    ContDiff ℝ q (fun t => axesAvg r q l F (x + Pi.single i t)) := by
  obtain ⟨u, hu⟩ := axesAvg_slice hF hr q hi x
  rw [hu]
  exact smooth_contDiff (continuous_axis_slice (axesAvg_continuous r q u hF) i x) r q

private def axisRestriction (F : (Fin d → ℝ) → ℂ) (i : Fin d) (x : Fin d → ℝ) : ℝ → ℂ :=
  fun v => F (x + Pi.single i v)

private theorem restriction_bound {B : ℝ} (hb : ∀ y, ‖F y‖ ≤ B)
    (i : Fin d) (x : Fin d → ℝ) : ∀ v, ‖axisRestriction F i x v‖ ≤ B := by
  intro v
  unfold axisRestriction
  exact hb (x + Pi.single i v)

private theorem restriction_continuous (hF : Continuous F) (i : Fin d) (x : Fin d → ℝ) :
    Continuous (axisRestriction F i x) := continuous_axis_slice hF i x

private theorem smooth_axis_bound (hF : Continuous F) {B : ℝ} (hb : ∀ x, ‖F x‖ ≤ B)
    (hr : 0 < r) {a q : ℕ} (ha : a ≤ q) (i : Fin d) (x : Fin d → ℝ) :
    ∀ t, ‖iteratedDeriv a (smooth r q (axisRestriction F i x)) t‖ ≤ B * (1 / r)^a :=
  @smooth_bound (axisRestriction F i x) B r (restriction_continuous hF i x)
    (restriction_bound hb i x) hr a q ha

theorem axesAvg_bound (hF : Continuous F) {B : ℝ} (hb : ∀ x, ‖F x‖ ≤ B)
    (hr : 0 < r) {a q : ℕ} (ha : a ≤ q) {l : List (Fin d)} {i : Fin d}
    (hi : i ∈ l) (x : Fin d → ℝ) (t : ℝ) :
    ‖iteratedDeriv a (fun v => axesAvg r q l F (x + Pi.single i v)) t‖ ≤ B * (1 / r)^a := by
  obtain ⟨u, hu⟩ := axesAvg_slice hF hr q hi x
  rw [hu]
  change ‖iteratedDeriv a (smooth r q (axisRestriction (axesAvg r q u F) i x)) t‖ ≤ _
  exact smooth_axis_bound (F := axesAvg r q u F) (B := B)
    (axesAvg_continuous r q u hF) (axesAvg_norm_le hr q u hb) hr ha i x t

end
end Q484.FourierCut

