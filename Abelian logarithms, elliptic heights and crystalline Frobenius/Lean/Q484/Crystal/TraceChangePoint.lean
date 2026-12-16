import Q484.Crystal.Chord
import Q484.Crystal.PartialHom
import Q484.Crystal.AvoidVertical

namespace Q484.Crystal
open Filter WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
variable {L : Type*} [Field L] (W : WeierstrassCurve L) [W.IsElliptic]
  (v : VariableChange L)

def traceChangeX (x : L) := (↑(v.u⁻¹) : L)^2 * (x - v.r)
def traceChangeY (x y : L) := (↑(v.u⁻¹) : L)^3 * (y - v.s * (x - v.r) - v.t)

set_option maxHeartbeats 800000 in
theorem trace_change_iff (x y : L) :
    (v • W).toAffine.Nonsingular (traceChangeX v x) (traceChangeY v x y) ↔
      W.toAffine.Nonsingular x y := by
  rw [← equation_iff_nonsingular, ← equation_iff_nonsingular, equation_iff', equation_iff']
  have hk : (↑(v.u⁻¹) : L) ^ 6 ≠ 0 := pow_ne_zero _ (v.u⁻¹).ne_zero
  conv_rhs => rw [← mul_eq_zero_iff_left hk]
  apply iff_of_eq
  congr 1
  simp only [traceChangeX, traceChangeY, toAffine, variableChange_def]
  ring

def traceChangePoint : W.toAffine.Point → (v • W).toAffine.Point
  | .zero => .zero
  | .some x y h => .some _ _ ((trace_change_iff W v x y).mpr h)

omit [W.IsElliptic] in
private theorem trace_change_chord (x y u z r s : L)
    (h : chordEquations W.toAffine x y u z r s) :
    chordEquations (v • W).toAffine (traceChangeX v x) (traceChangeY v x y)
      (traceChangeX v u) (traceChangeY v u z) (traceChangeX v r) (traceChangeY v r s) := by
  rcases h with ⟨h₁,h₂⟩
  simp only [chordEquations, traceChangeX, traceChangeY, toAffine, variableChange_def]
  constructor
  · linear_combination (↑(v.u⁻¹) : L)^6 * h₁
  · linear_combination (↑(v.u⁻¹) : L)^5 * h₂

variable [DecidableEq L] [IsAlgClosed L] [Infinite L]

theorem trace_change_add (P Q : W.toAffine.Point) :
    traceChangePoint W v (P+Q) = traceChangePoint W v P + traceChangePoint W v Q := by
  let : Infinite W.toAffine.Point := infinite_affine_points W.toAffine
  have he : ∀ p ∈ (Set.univ : Set W.toAffine.Point), ∀ᶠ q in cofinite,
      traceChangePoint W v (p+q) = traceChangePoint W v p + traceChangePoint W v q := by
    intro p _
    cases p with
    | zero =>
      exact Eventually.of_forall fun q => by
        change traceChangePoint W v (0 + q) = 0 + traceChangePoint W v q
        rw [zero_add, zero_add]
    | some x y h =>
      filter_upwards [avoid_vertical_abscissa W.toAffine x] with q hq
      cases q with
      | zero => exact False.elim (hq.1 rfl)
      | some u z g =>
        have hx : x ≠ u := Ne.symm hq.2
        have hn : traceChangeX v x ≠ traceChangeX v u := by
          unfold traceChangeX
          intro e
          have hsub := mul_left_cancel₀ (pow_ne_zero 2 (v.u⁻¹).ne_zero) e
          apply hx
          linear_combination hsub
        have eq := Point.add_of_X_ne (h₁ := h) (h₂ := g) hx
        have hc := (chord_add_iff h g _ hx).mp eq
        rw [eq]
        simp only [traceChangePoint]
        exact ((chord_add_iff _ _ _ hn).mpr (trace_change_chord W v _ _ _ _ _ _ hc)).symm
  obtain ⟨F,hF,_⟩ := partial_hom_cofinite Set.univ (by simp) (traceChangePoint W v) he
  rw [← hF _ (Set.mem_univ _), ← hF P (Set.mem_univ _), ← hF Q (Set.mem_univ _), map_add]

end
end Q484.Crystal
