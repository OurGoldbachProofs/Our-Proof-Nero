import MultDual
import MultIntegral
import MultHoles
import MultExcess
open Set MeasureTheory
open scoped ENNReal
namespace Multiples
variable {S : Set ℝ}

theorem Admissible.restrict {A : Set ℝ} (ha : Admissible S) (sub : A ⊆ S) :
    Admissible A := fun x hx m n hm hn h k => ha x hx m n hm hn (sub h) (sub k)

theorem budget (hs : MeasurableSet S) (ha : Admissible S) {w : ℝ → ℝ}
    (hw : Measurable w) (hz : ∀ x, x ≤ 1 → w x = 0) :
    (∫⁻ y in S, W w y) ≤ ∫⁻ x, ENNReal.ofReal (w x) := by
  simpa using dual hs MeasurableSet.empty ha hw hz (by simp)

theorem covered (hs : MeasurableSet S) {w : ℝ → ℝ}
    (h : ∀ x ∈ S, 1 ≤ W w x) : volume S ≤ ∫⁻ y in S, W w y := by
  simpa [setLIntegral_const] using
    (setLIntegral_mono' (μ := volume) (f := fun _ => 1) (g := W w) hs h)

theorem last_budget (hs : MeasurableSet S) (ha : Admissible S) (T : ℝ) :
    (∫⁻ y in S, W (weight T) y) ≤
      ENNReal.ofReal (19/12 + max (min T (27/4) - 20/3) 0 / 60) :=
  (budget hs ha (weight_measurable T) (fun _ h => weight_zero T h)).trans_eq (weight_integral T)

theorem total_budget (hs : MeasurableSet S) (ha : Admissible S) :
    (∫⁻ y in S, W (weight (27/4)) y) ≤ ENNReal.ofReal (1141/720) := by
  have h := last_budget hs ha (27/4)
  norm_num [max_def] at h ⊢
  exact h

theorem equality_meas : MeasurableSet equalitySet := by
  unfold equalitySet
  measurability

theorem cost_outside (hs : MeasurableSet S) (ha : Admissible S)
    (all : ∀ x ∈ S, 1 ≤ W (weight (27/4)) x)
    (outside : ∀ x ∈ S, x ∉ equalitySet → ENNReal.ofReal (1+1/500) ≤ W (weight (27/4)) x) :
    volume S + ENNReal.ofReal (1/500) * volume (S \ equalitySet) ≤ ENNReal.ofReal (1141/720) := by
  have point : ∀ x ∈ S, 1 + (S \ equalitySet).indicator
      (fun _ => ENNReal.ofReal (1/500)) x ≤ W (weight (27/4)) x := by
    intro x hx
    by_cases h : x ∈ equalitySet
    · simpa [h] using all x hx
    · have b := outside x hx h
      rw [ENNReal.ofReal_add (by norm_num) (by norm_num)] at b
      simpa [hx,h] using b
  have h := (setLIntegral_mono' (μ := volume)
    (f := fun x => 1 + (S \ equalitySet).indicator (fun _ => ENNReal.ofReal (1/500)) x)
    (g := W (weight (27/4))) hs point).trans (total_budget hs ha)
  rw [lintegral_add_left measurable_const, setLIntegral_indicator (hs.diff equality_meas),
    inter_eq_self_of_subset_left sdiff_subset, setLIntegral_const, setLIntegral_const, one_mul] at h
  exact h

theorem cost_holes (hs : MeasurableSet S) (ha : Admissible S)
    (all : ∀ x ∈ S, 1 ≤ W (weight (27/4)) x) :
    volume (S ∩ equalitySet) + (ENNReal.ofReal (5/12) * volume (Ioc (20/3) (27/4) \ S)
      + ENNReal.ofReal (19/40) * volume (Ioc (9/2) (14/3) \ S)) ≤ ENNReal.ofReal (1141/720) := by
  obtain ⟨H,hh,he,hb⟩ := holes_lower hs
  have i := hs.inter equality_meas
  have h := dual i hh (ha.restrict inter_subset_left) (weight_measurable (27/4))
    (fun _ k => weight_zero (27/4) k) he
  rw [weight_integral] at h
  have b := (add_le_add (covered i (w := weight (27/4)) (fun x hx => all x hx.1)) hb).trans h
  norm_num [max_def] at b ⊢
  exact b
#print axioms cost_holes
#print axioms cost_outside
end Multiples
