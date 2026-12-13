import Mathlib
open MeasureTheory Filter Metric Set
open scoped ENNReal Topology
namespace SymHolder
variable {Q : Type*} [AddCommGroup Q] [MetricSpace Q] [IsTopologicalAddGroup Q]
    [SecondCountableTopology Q] [MeasurableSpace Q] [BorelSpace Q]

set_option maxHeartbeats 1000000 in
theorem pointwise (μ : Measure Q) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (translation : ∀ x y z : Q, dist (x+y) (x+z) = dist y z)
    {A D : Set Q} {b : Q → ℝ} (hA : MeasurableSet A) (sub : D ⊆ A)
    (hd : ∀ x ∈ D, Tendsto (fun r => μ (ball x r \ A) / μ (ball x r)) (𝓝[>] (0:ℝ)) (𝓝 0))
    (cb : ContinuousOn b A) {h : Q}
    (mid : ∀ᵐ x ∂μ, x ∈ A → x+h ∈ A → x-h ∈ A → b (x-h)+b (x+h) ≤ 2*b x)
    (x : Q) (hx : x ∈ D) (hp : x+h ∈ D) (hm : x-h ∈ D) :
    b (x-h)+b (x+h) ≤ 2*b x := by
  let bad (y : Q) (r : ℝ) := (y + ·) ⁻¹' (ball y r \ A)
  have translate (y : Q) (B : Set Q) (hB : MeasurableSet B) :
      μ ((y + ·) ⁻¹' B) = μ B := by
    rw [← Measure.map_apply (by fun_prop) hB, map_add_left_eq_self]
  have distance (y t : Q) : dist (y+t) y = dist t 0 := by simpa using translation y t 0
  have small (y : Q) (hy : y ∈ D) :
      Tendsto (fun r => μ (bad y r) / μ (ball (0:Q) r)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply (hd y hy).congr'
    filter_upwards with r
    have e : (y + ·) ⁻¹' ball y r = ball (0:Q) r := by
      ext t
      simp [Metric.mem_ball,distance]
    unfold bad
    rw [translate _ _ (measurableSet_ball.diff hA)]
    rw [← translate y _ (measurableSet_ball (x := y)), e]
  have s := ((small x hx).add (small (x+h) hp)).add (small (x-h) hm)
  simp only [zero_add] at s
  let G := {t : Q | x+t ∈ A ∧ x+h+t ∈ A ∧ x-h+t ∈ A ∧
    b (x-h+t)+b (x+h+t) ≤ 2*b (x+t)}
  have cl : (0:Q) ∈ closure G := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨r,hr,hr',hs⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
      ((eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds |>.and
        (s.eventually (eventually_lt_nhds (by norm_num : (0:ℝ≥0∞) < 1))))).exists
    change 0 < r at hr
    let B := (bad x r ∪ bad (x+h) r) ∪ bad (x-h) r
    have notsub : ¬ ball (0:Q) r ≤ᵐ[μ] B := by
      intro incl
      have le := measure_mono_ae incl
      have bd : μ (ball (0:Q) r) ≤ μ (bad x r) + μ (bad (x+h) r) + μ (bad (x-h) r) :=
        le.trans ((measure_union_le _ _).trans (add_le_add (measure_union_le (bad x r) (bad (x+h) r)) le_rfl))
      simp only [← ENNReal.add_div] at hs
      have hdiv := ENNReal.div_le_div_right bd (μ (ball (0:Q) r))
      rw [ENNReal.div_self (measure_ball_pos μ 0 hr).ne' (measure_ne_top _ _)] at hdiv
      exact hs.not_ge hdiv
    have am := (measurePreserving_add_left μ x).quasiMeasurePreserving.ae mid
    by_contra hn
    apply notsub
    filter_upwards [am] with t ht
    intro ht'
    change t ∈ B
    by_contra no
    have good (y : Q) (inc : bad y r ⊆ B) : y+t ∈ A := by
      by_contra out
      exact no (inc (show y+t ∈ ball y r \ A from
        ⟨mem_ball.mpr ((distance _ _).trans_lt (mem_ball.mp ht')),out⟩))
    have a := good x (by unfold B; exact fun _ u => .inl (.inl u))
    have p := good (x+h) (by unfold B; exact fun _ u => .inl (.inr u))
    have m := good (x-h) (by unfold B; exact fun _ u => .inr u)
    rw [show x+t+h = x+h+t by abel,show x+t-h = x-h+t by abel] at ht
    exact hn ⟨t,⟨a,p,m,ht a p m⟩,by rw [dist_comm]; exact (mem_ball.mp ht').trans hr'⟩
  have cont (y : Q) (hy : y ∈ D) (onG : ∀ t ∈ G, y+t ∈ A) :
      ContinuousWithinAt (fun t => b (y+t)) G 0 :=
    (cb (y+0) (by simpa using sub hy)).comp
      (show ContinuousWithinAt (fun t => y+t) G 0 by fun_prop) onG
  haveI := mem_closure_iff_nhdsWithin_neBot.mp cl
  have l := ((cont _ hm (fun _ u => u.2.2.1)).add (cont _ hp (fun _ u => u.2.1))).tendsto
  have r := ((continuousWithinAt_const (b := (2:ℝ))).mul (cont _ hx (fun _ u => u.1)) :
    ContinuousWithinAt (fun t => (2:ℝ)*b (x+t)) G 0).tendsto
  have final : b (x-h+0)+b (x+h+0) ≤ 2*b (x+0) := le_of_tendsto_of_tendsto l r (eventually_mem_nhdsWithin.mono fun _ u => u.2.2.2)
  simpa only [add_zero] using final
#print axioms pointwise
end SymHolder
