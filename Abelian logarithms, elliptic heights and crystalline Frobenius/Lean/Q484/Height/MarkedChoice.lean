import Q484.Height.MarkSequence
import Q484.Height.StageGrid

namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Main Q484.Stopping Filter
noncomputable section
variable {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]

def markStopped (r d : ℕ) (w : Col I J → ℂ) (H : ℕ → ℤ) (l j : ℕ) : Prop :=
  let h := pureCoordinates (2*r) w
  let F := stageForms (symmetryForms (Col I J) (2*r)) h H (stageError d l)
  j < d ∧ equationSpace ℂ (F (j+1)) = equationSpace ℂ (F j) ∧
    equationSpace ℚ (F (j+1)) = equationSpace ℚ (F j) ∧
    ∀ f : MarkWord I J (2*r) → ℤ, (∀ y, |f y| ≤ H j) →
      ‖integralForm ℂ f h‖ < stageError d l j →
      ∀ x ∈ equationSpace ℂ (F j), integralForm ℂ f x = 0

theorem choose_marked_sequence (r d : ℕ)
    (hd : d = Fintype.card (MarkWord I J (2*r)))
    (w : Col I J → ℂ) (hw : w .scalar ≠ 0) (H : ℕ → ℕ → ℤ)
    (hH : ∀ᶠ l : ℕ in atTop, ∀ i < d, H l i ≤ (2:ℤ)^l) :
    ∃ j : ℕ → ℕ, Tendsto (fun l => stageSize d l (j l)) atTop atTop ∧
      (∀ᶠ l in atTop, markStopped r d w (H l) l (j l)) ∧
      ∀ᶠ l : ℕ in atTop, ∀ i < j l,
        H l i ≤ ((2^((stageSize d l (j l))^4) : ℕ) : ℤ) ∧
        stageError d l i ≤ ((2:ℝ)^(2*(stageSize d l (j l))^5))⁻¹ := by
  classical
  let P : ℕ → ℕ → Prop := fun l j => markStopped r d w (H l) l j ∧
    ∀ i < j, H l i ≤ ((2^((stageSize d l j)^4) : ℕ) : ℤ) ∧
      stageError d l i ≤ ((2:ℝ)^(2*(stageSize d l j)^5))⁻¹
  have hex : ∀ᶠ l : ℕ in atTop, ∃ j, P l j := by
    filter_upwards [eventual_pure_stage (2*r) w .scalar hw d hd, hH] with l h hbound
    obtain ⟨j,hj,hc,hq,_,hprev,hstop⟩ := h (H l) hbound
    exact ⟨j,⟨hj,hc,hq,hstop⟩,hprev⟩
  let j : ℕ → ℕ := fun l => if h : ∃ i, P l i then Classical.choose h else 0
  have hp : ∀ᶠ l in atTop, P l (j l) := by
    filter_upwards [hex] with l h
    simpa only [j, dif_pos h] using Classical.choose_spec h
  refine ⟨j, tendsto_atTop.2 ?_, hp.mono (fun _ h => h.1), hp.mono (fun _ h => h.2)⟩
  intro N
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with l hl hl1
  exact hl.trans (stageSize_ge d l (j l) hl1)

end
end Q484.Height
