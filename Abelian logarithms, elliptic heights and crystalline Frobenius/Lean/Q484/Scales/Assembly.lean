import Q484.Scales.Base
import Q484.Main.StageChoice

namespace Q484.Scales
open Filter Asymptotics Q484.Main Q484.Stopping Q484.Readout

theorem along_stages {d : ℕ} {j : ℕ → ℕ} (hj : ∀ᶠ r in atTop, j r < d)
    {P : ℕ → ℕ → Prop} (h : ∀ i < d, ∀ᶠ r in atTop, P r i) :
    ∀ᶠ r in atTop, P r (j r) := by
  have hu : ∀ᶠ r in atTop, ∀ i : Fin d, P r i :=
    eventually_all.mpr (fun i => h i i.isLt)
  filter_upwards [hj, hu] with r hr hP
  exact hP ⟨j r, hr⟩

theorem littleO_stages {d : ℕ} {j : ℕ → ℕ} (hj : ∀ᶠ r in atTop, j r < d)
    (f g : ℕ → ℕ → ℝ) (h : ∀ i < d, (fun r => f r i) =o[atTop] (fun r => g r i)) :
    (fun r => f r (j r)) =o[atTop] (fun r => g r (j r)) := by
  refine isLittleO_iff.mpr fun ε hε => ?_
  exact along_stages hj (P := fun r i => ‖f r i‖ ≤ ε * ‖g r i‖)
    (fun i hi => (h i hi).def hε)

theorem degree_top_stages {b d : ℕ} {j : ℕ → ℕ} (hb : 0 < b)
    (hj : ∀ᶠ r in atTop, j r < d) :
    Tendsto (fun r => degree b r (j r)) atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  exact along_stages hj (P := fun r i => n ≤ degree b r i)
    (fun i _ => (degree_top hb i).eventually (eventually_ge_atTop n))

theorem choose_levels {ι : Type} [Fintype ι] [DecidableEq ι] (k : ℕ)
    {τ : ℂ} (hτ : τ ≠ 0) (U : Matrix ι ι ℂ) (v : ι → ℂ)
    (d : ℕ) (hd : d = Fintype.card (Fin k → Letter ι)) {b : ℕ} (hb : 0 < b) :
    let F := stageSystem k τ U v d (level b d) (cutoff b)
    ∃ j : ℕ → ℕ, Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop ∧
      Tendsto (fun r => degree b r (j r)) atTop atTop ∧
      ∀ᶠ r in atTop, j r < d ∧
        equationSpace ℂ (F r (j r+1)) = equationSpace ℂ (F r (j r)) ∧
        equationSpace ℚ (F r (j r+1)) = equationSpace ℚ (F r (j r)) ∧
        Metric.infDist (sample k τ U v) (equationSpace ℂ (F r (j r)) : Set _) ≤
          ((2:ℝ)^((stageSize d (level b d r) (j r))^5))⁻¹ ∧
        ∀ f : (Fin k → Letter ι) → ℤ, (∀ y, |f y| ≤ cutoff b r (j r)) →
          ‖integralForm ℂ f (sample k τ U v)‖ < stageError d (level b d r) (j r) →
          ∀ z ∈ equationSpace ℂ (F r (j r)), integralForm ℂ f z = 0 := by
  intro F
  have hcut : ∀ᶠ r in atTop, ∀ i < d, cutoff b r i ≤ (2:ℤ)^level b d r := by
    filter_upwards [eventually_ge_atTop 1] with r hr
    exact fun _ hi => cutoff_le hb hr hi.le
  obtain ⟨j, hm, h⟩ := stage_choice k hτ U v d hd (cutoff b) (level b d) (level_top b d) hcut
  exact ⟨j, hm, degree_top_stages hb (d := d) (j := j) (h.mono fun _ hh => hh.1), h⟩

end Q484.Scales
