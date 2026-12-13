import SymHolderTwice
import SymHolderDensity
open MeasureTheory Metric Set
open scoped ENNReal
namespace SymHolder
variable {Q : Type*} [MetricSpace Q] [AddCommGroup Q] [IsTopologicalAddGroup Q]
    [IsIsometricVAdd Q Q] [CompactSpace Q] [MeasurableSpace Q] [BorelSpace Q]

private theorem gap (x y : Q) : dist (x-y) 0 = dist x y := by
  simpa [sub_eq_add_neg, add_comm] using dist_add_left (-y) x y

private theorem radius {x u w : Q} {r : ℝ}
    (hu : u ∈ ball x (r/4)) (hw : w ∈ ball x (r/4)) :
    u+u-w ∈ ball x r ∧ dist (u-w) 0 < r := by
  rw [mem_ball] at hu hw
  have ub := dist_triangle u x w
  rw [dist_comm x w] at ub
  have eq : dist (u+u-w) u = dist u w := by
    simpa only [← add_sub_assoc, gap, add_zero] using dist_add_left u (u-w) 0
  rw [mem_ball,gap]
  constructor
  · linarith [dist_triangle (u+u-w) u x,dist_nonneg (x := u) (y := x)]
  · linarith [dist_nonneg (x := u) (y := x)]

private theorem escape (μ : Measure Q) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {α : Q} (hd : DenseRange fun n : ℤ => n • α) (u v : Q) {A B : Set Q}
    (mB : MeasurableSet B) (small : 4 * μ B < μ A) :
    ∃ w ∈ A, w ∉ B ∧ u+u-w ∉ B ∧ w+w-v ∉ B := by
  have ref : μ {w | u+u-w ∈ B} = μ B := by
    have m : Measurable (fun w : Q => u+u-w) := by fun_prop
    change μ ((fun w : Q => u+u-w) ⁻¹' B) = μ B
    rw [← Measure.map_apply m mB]
    have eq : (fun w : Q => u+u-w) = (u+u + ·) ∘ Neg.neg := by
      funext w; simp [sub_eq_add_neg]
    rw [eq, ← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_neg_eq_self, map_add_left_eq_self]
  by_contra! h
  apply small.not_ge
  have sub : A ⊆ (B ∪ {w | u+u-w ∈ B}) ∪ {w | w+w-v ∈ B} := by
    intro w hw
    by_cases a : w ∈ B
    · exact .inl (.inl a)
    by_cases b : u+u-w ∈ B
    · exact .inl (.inr b)
    exact .inr (h w hw a b)
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  refine le_trans (add_le_add (measure_union_le _ _) (twice_le μ hd v mB)) ?_
  rw [ref]
  exact le_of_eq (by ring)

theorem step (μ : Measure Q) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {α : Q} (hd : DenseRange fun n : ℤ => n • α) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (double : ∀ x : Q, ∀ r : ℝ, 0 < r → μ (ball x (4*r)) ≤ C * μ (ball x r))
    {A : Set Q} (hA : MeasurableSet A) (hp : μ A ≠ 0) {b : Q → ℝ} {δ : ℝ}
    (hδ : 0 < δ)
    (mid : ∀ x ∈ A, ∀ h : Q, dist h 0 < δ → x-h ∈ A → x+h ∈ A →
      b (x-h) + b (x+h) ≤ 2*b x) :
    ∃ A₀ : Set Q, MeasurableSet A₀ ∧ A₀ ⊆ A ∧ μ A₀ ≠ 0 ∧ ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ x ∈ A₀, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ u ∈ A ∩ Metric.ball x (r/4), ∀ v ∈ A ∩ Metric.ball x (r/4),
        ∃ w ∈ A ∩ Metric.ball x r, ∃ a ∈ A ∩ Metric.ball x r, ∃ c ∈ A ∩ Metric.ball x r,
          b w + b a ≤ 2 * b u ∧ b v + b c ≤ 2 * b w := by
  have fin : 4*C ≠ ⊤ := by finiteness
  have fin' : 4*C+1 ≠ ⊤ := by finiteness
  have pos : 0 < (4*C+1)⁻¹ := ENNReal.inv_pos.mpr fin'
  have lt : 4*C*(4*C+1)⁻¹ < 1 := by
    have lt := ENNReal.lt_add_right fin (one_ne_zero : (1:ℝ≥0∞) ≠ 0)
    have lt' := ENNReal.mul_lt_mul_left pos.ne' (ENNReal.inv_ne_top.mpr (lt_of_le_of_lt (bot_le : (0:ℝ≥0∞) ≤ 4*C) lt).ne') lt
    rwa [ENNReal.mul_inv_cancel (lt_of_le_of_lt (bot_le : (0:ℝ≥0∞) ≤ 4*C) lt).ne' fin'] at lt'
  obtain ⟨S,ms,sub,ne,_,r₁,h₁,H⟩ := density μ hC double hA hp pos
  refine ⟨S,ms,sub,ne,min δ (r₁/2),lt_min hδ (by linarith),?_⟩
  intro x hx r hr hr' u hu v hv
  obtain ⟨rδ,r₁'⟩ := le_min_iff.mp hr'
  have small : 4 * μ (ball x r \ A) < μ (ball x (r/4)) := by
    have h := double x (r/4) (by linarith)
    rw [show 4*(r/4) = r by ring] at h
    calc
      _ ≤ 4 * ((4*C+1)⁻¹ * (C * μ (ball x (r/4)))) :=
        mul_le_mul_right ((H x hx r hr (by linarith)).trans (mul_le_mul_right h _)) _
      _ = 4*C*(4*C+1)⁻¹ * μ (ball x (r/4)) := by ring
      _ < 1 * μ (ball x (r/4)) := ENNReal.mul_lt_mul_left
        (measure_ball_pos μ x (by linarith : 0 < r/4)).ne' (measure_ne_top _ _) lt
      _ = _ := one_mul _
  obtain ⟨w,hw,a,d,e⟩ := escape μ hd u v (measurableSet_ball.diff hA) small
  have wr := ball_subset_ball (show r/4 ≤ r by linarith) hw
  have wa : w ∈ A := by by_contra t; exact a ⟨wr,t⟩
  obtain ⟨da,du⟩ := radius hu.2 hw
  obtain ⟨ea,ev⟩ := radius hw hv.2
  have l : u+u-w ∈ A := by by_contra t; exact d ⟨da,t⟩
  have k : w+w-v ∈ A := by by_contra t; exact e ⟨ea,t⟩
  refine ⟨w,⟨wa,wr⟩,_,⟨l,da⟩,_,⟨k,ea⟩,?_,?_⟩
  · simpa only [sub_sub_cancel, ← add_sub_assoc] using
      mid u hu.1 (u-w) (du.trans_le rδ) (by simpa using wa) (by rwa [← add_sub_assoc])
  · simpa only [sub_sub_cancel, ← add_sub_assoc] using
      mid w wa (w-v) (ev.trans_le rδ) (by simpa using hv.1) (by rwa [← add_sub_assoc])
#print axioms step
end SymHolder

