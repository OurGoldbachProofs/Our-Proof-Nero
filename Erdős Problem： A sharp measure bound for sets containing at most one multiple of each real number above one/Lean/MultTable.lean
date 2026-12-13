import MultDefs
namespace Multiples
namespace Table
theorem pos (a b x : ℝ) : 0 ≤ cutoff a b x := by
  unfold cutoff
  split <;> norm_num

theorem active {a b x : ℝ} (h : a < x) (u : x ≤ b) : cutoff a b x = 1 :=
  ite_eq_left ⟨h,u⟩

theorem row {w : ℝ → ℝ} {y a b c d e f k : ℝ}
    (ha : a ≤ w y) (hb : b ≤ w (y/2)) (hc : c ≤ w (y/3))
    (hd : d ≤ w (y/4)) (he : e ≤ w (y/5)) (hf : f ≤ w (y/6))
    (h : k ≤ a + b/2 + c/3 + d/4 + e/5 + f/6) :
    k ≤ ∑ m ∈ Finset.range 7, w (y/m)/m := by
  norm_num [Finset.sum_range_succ]
  linarith only [ha,hb,hc,hd,he,hf,h]

theorem zero {T x : ℝ} : 0 ≤ weight T x := by
  unfold weight
  linarith only [pos 1 2 x, pos 1 (5/3) x, pos 1 (3/2) x, pos (9/4) (5/2) x, pos (20/3/5) (min T (27/4)/5) x]

theorem one {T x : ℝ} (h : 1 < x) (u : x ≤ 2) : 1 ≤ weight T x := by
  unfold weight
  rw [active (a := 1) (b := 2) (x := x) (by linarith) (by linarith)]
  linarith only [pos 1 (5/3) x, pos 1 (3/2) x, pos (9/4) (5/2) x, pos (20/3/5) (min T (27/4)/5) x]

theorem mid {T x : ℝ} (h : 1 < x) (u : x ≤ (5/3)) : 57/40 ≤ weight T x := by
  unfold weight
  rw [active (a := 1) (b := 2) (x := x) (by linarith) (by linarith)]
  rw [active (a := 1) (b := (5/3)) (x := x) (by linarith) (by linarith)]
  linarith only [pos 1 (3/2) x, pos (9/4) (5/2) x, pos (20/3/5) (min T (27/4)/5) x]

theorem two {T x : ℝ} (h : 1 < x) (u : x ≤ (3/2)) : 2 ≤ weight T x := by
  unfold weight
  rw [active (a := 1) (b := 2) (x := x) (by linarith) (by linarith)]
  rw [active (a := 1) (b := (5/3)) (x := x) (by linarith) (by linarith)]
  rw [active (a := 1) (b := (3/2)) (x := x) (by linarith) (by linarith)]
  linarith only [pos (9/4) (5/2) x, pos (20/3/5) (min T (27/4)/5) x]

theorem tiny {T x : ℝ} (h : 9/4 < x) (u : x ≤ (5/2)) : 1/20 ≤ weight T x := by
  unfold weight
  rw [active (a := (9/4)) (b := (5/2)) (x := x) (by linarith) (by linarith)]
  linarith only [pos 1 2 x, pos 1 (5/3) x, pos 1 (3/2) x, pos (20/3/5) (min T (27/4)/5) x]

theorem boost {T x : ℝ} (h : 20/3/5 < x) (u : x ≤ 27/4/5) (t : x ≤ T/5) : 25/12 ≤ weight T x := by
  unfold weight
  rw [active (a := 1) (b := 2) (x := x) (by linarith) (by linarith)]
  rw [active (a := 1) (b := (5/3)) (x := x) (by linarith) (by linarith)]
  rw [active (a := 1) (b := (3/2)) (x := x) (by linarith) (by linarith)]
  rw [active (a := (20/3/5)) (b := (min T (27/4)/5)) (x := x) (by linarith) (by apply (le_div_iff₀ (by norm_num : (0:ℝ) < 5)).mpr; apply le_min <;> linarith)]
  linarith only [pos (9/4) (5/2) x]

theorem szero {x : ℝ} : 0 ≤ smallWeight x := by
  unfold smallWeight
  linarith only [pos 1 2 x, pos 1 (3/2) x]

theorem sone {x : ℝ} (h : 1 < x) (u : x ≤ 2) : 1 ≤ smallWeight x := by
  unfold smallWeight
  rw [active (a := 1) (b := 2) (x := x) (by linarith) (by linarith)]
  linarith only [pos 1 (3/2) x]

theorem stwo {x : ℝ} (h : 1 < x) (u : x ≤ (3/2)) : 2 ≤ smallWeight x := by
  unfold smallWeight
  rw [active (a := 1) (b := 2) (x := x) (by linarith) (by linarith)]
  rw [active (a := 1) (b := (3/2)) (x := x) (by linarith) (by linarith)]
  linarith only []

end Table
open Table

set_option maxHeartbeats 2400000 in
theorem table_bound {T y : ℝ} (hy : 1 < y) (h7 : y ≤ 7) (ht : y ≤ T) :
    1 ≤ ∑ m ∈ Finset.range 7, weight T (y/m)/m := by
  rcases le_or_gt y (2) with upper | lower0
  · refine Table.row (y := y) (w := weight T)
      (Table.one (x := y) (by linarith) (by linarith)) (Table.zero (x := y/2))
      (Table.zero (x := y/3)) (Table.zero (x := y/4))
      (Table.zero (x := y/5)) (Table.zero (x := y/6)) (by norm_num)
  rcases le_or_gt y (3) with upper | lower1
  · refine Table.row (y := y) (w := weight T)
      (Table.zero (x := y)) (Table.two (x := y/2) (by linarith) (by linarith))
      (Table.zero (x := y/3)) (Table.zero (x := y/4))
      (Table.zero (x := y/5)) (Table.zero (x := y/6)) (by norm_num)
  rcases le_or_gt y (4) with upper | lower2
  · refine Table.row (y := y) (w := weight T)
      (Table.zero (x := y)) (Table.one (x := y/2) (by linarith) (by linarith))
      (Table.two (x := y/3) (by linarith) (by linarith)) (Table.zero (x := y/4))
      (Table.zero (x := y/5)) (Table.zero (x := y/6)) (by norm_num)
  rcases le_or_gt y (9/2) with upper | lower3
  · refine Table.row (y := y) (w := weight T)
      (Table.zero (x := y)) (Table.zero (x := y/2))
      (Table.two (x := y/3) (by linarith) (by linarith)) (Table.two (x := y/4) (by linarith) (by linarith))
      (Table.zero (x := y/5)) (Table.zero (x := y/6)) (by norm_num)
  rcases le_or_gt y (5) with upper | lower4
  · refine Table.row (y := y) (w := weight T)
      (Table.zero (x := y)) (Table.tiny (x := y/2) (by linarith) (by linarith))
      (Table.mid (x := y/3) (by linarith) (by linarith)) (Table.two (x := y/4) (by linarith) (by linarith))
      (Table.zero (x := y/5)) (Table.zero (x := y/6)) (by norm_num)
  rcases le_or_gt y (6) with upper | lower5
  · refine Table.row (y := y) (w := weight T)
      (Table.zero (x := y)) (Table.zero (x := y/2))
      (Table.one (x := y/3) (by linarith) (by linarith)) (Table.two (x := y/4) (by linarith) (by linarith))
      (Table.two (x := y/5) (by linarith) (by linarith)) (Table.zero (x := y/6)) (by norm_num)
  rcases le_or_gt y (20/3) with upper | lower6
  · refine Table.row (y := y) (w := weight T)
      (Table.zero (x := y)) (Table.zero (x := y/2))
      (Table.zero (x := y/3)) (Table.mid (x := y/4) (by linarith) (by linarith))
      (Table.two (x := y/5) (by linarith) (by linarith)) (Table.two (x := y/6) (by linarith) (by linarith)) (by norm_num)
  rcases le_or_gt y (27/4) with upper | lower7
  · refine Table.row (y := y) (w := weight T)
      (Table.zero (x := y)) (Table.zero (x := y/2))
      (Table.zero (x := y/3)) (Table.one (x := y/4) (by linarith) (by linarith))
      (Table.boost (x := y/5) (by linarith) (by linarith) (by linarith)) (Table.two (x := y/6) (by linarith) (by linarith)) (by norm_num)
  refine Table.row (y := y) (w := weight T)
    (Table.zero (x := y)) (Table.zero (x := y/2))
    (Table.tiny (x := y/3) (by linarith) (by linarith)) (Table.one (x := y/4) (by linarith) (by linarith))
    (Table.two (x := y/5) (by linarith) (by linarith)) (Table.two (x := y/6) (by linarith) (by linarith)) (by norm_num)

set_option maxHeartbeats 2400000 in
theorem table_gap {y : ℝ} (hy : 1 < y) (h7 : y ≤ 7) (hout : y ∉ equalitySet) :
    1+1/500 ≤ ∑ m ∈ Finset.range 7, weight (27/4) (y/m)/m := by
  rcases le_or_gt y (5/3) with upper | lower0
  · refine Table.row (y := y) (w := weight (27/4))
      (Table.mid (x := y) (by linarith) (by linarith)) (Table.zero (x := y/2))
      (Table.zero (x := y/3)) (Table.zero (x := y/4))
      (Table.zero (x := y/5)) (Table.zero (x := y/6)) (by norm_num)
  rcases le_or_gt y (9/4) with upper | lower1
  · exact (hout (Or.inl (Or.inl (Or.inl (Or.inl (⟨lower0,upper⟩)))))).elim
  rcases le_or_gt y (5/2) with upper | lower2
  · refine Table.row (y := y) (w := weight (27/4))
      (Table.tiny (x := y) (by linarith) (by linarith)) (Table.two (x := y/2) (by linarith) (by linarith))
      (Table.zero (x := y/3)) (Table.zero (x := y/4))
      (Table.zero (x := y/5)) (Table.zero (x := y/6)) (by norm_num)
  rcases le_or_gt y (8/3) with upper | lower3
  · exact (hout (Or.inl (Or.inl (Or.inl (Or.inr ⟨lower2,upper⟩))))).elim
  rcases le_or_gt y (27/10) with upper | lower4
  · refine Table.row (y := y) (w := weight (27/4))
      (Table.zero (x := y)) (Table.boost (x := y/2) (by linarith) (by linarith) (by linarith))
      (Table.zero (x := y/3)) (Table.zero (x := y/4))
      (Table.zero (x := y/5)) (Table.zero (x := y/6)) (by norm_num)
  rcases le_or_gt y (3) with upper | lower5
  · exact (hout (Or.inl (Or.inl (Or.inr ⟨lower4,upper⟩)))).elim
  rcases le_or_gt y (4) with upper | lower6
  · refine Table.row (y := y) (w := weight (27/4))
      (Table.zero (x := y)) (Table.one (x := y/2) (by linarith) (by linarith))
      (Table.two (x := y/3) (by linarith) (by linarith)) (Table.zero (x := y/4))
      (Table.zero (x := y/5)) (Table.zero (x := y/6)) (by norm_num)
  rcases le_or_gt y (9/2) with upper | lower7
  · refine Table.row (y := y) (w := weight (27/4))
      (Table.zero (x := y)) (Table.zero (x := y/2))
      (Table.two (x := y/3) (by linarith) (by linarith)) (Table.two (x := y/4) (by linarith) (by linarith))
      (Table.zero (x := y/5)) (Table.zero (x := y/6)) (by norm_num)
  rcases le_or_gt y (5) with upper | lower8
  · exact (hout (Or.inl (Or.inr ⟨lower7,upper⟩))).elim
  rcases le_or_gt y (6) with upper | lower9
  · refine Table.row (y := y) (w := weight (27/4))
      (Table.zero (x := y)) (Table.zero (x := y/2))
      (Table.one (x := y/3) (by linarith) (by linarith)) (Table.two (x := y/4) (by linarith) (by linarith))
      (Table.two (x := y/5) (by linarith) (by linarith)) (Table.zero (x := y/6)) (by norm_num)
  rcases le_or_gt y (20/3) with upper | lower10
  · refine Table.row (y := y) (w := weight (27/4))
      (Table.zero (x := y)) (Table.zero (x := y/2))
      (Table.zero (x := y/3)) (Table.mid (x := y/4) (by linarith) (by linarith))
      (Table.two (x := y/5) (by linarith) (by linarith)) (Table.two (x := y/6) (by linarith) (by linarith)) (by norm_num)
  exact (hout (Or.inr ⟨lower10,h7⟩)).elim

set_option maxHeartbeats 2400000 in
theorem small_table {y : ℝ} (hy : 1 < y) (hu : y ≤ 9/2) :
    1 ≤ ∑ m ∈ Finset.range 7, smallWeight (y/m)/m := by
  rcases le_or_gt y (2) with upper | lower0
  · refine Table.row (y := y) (w := smallWeight)
      (Table.sone (x := y) (by linarith) (by linarith)) (Table.szero (x := y/2))
      (Table.szero (x := y/3)) (Table.szero (x := y/4))
      (Table.szero (x := y/5)) (Table.szero (x := y/6)) (by norm_num)
  rcases le_or_gt y (3) with upper | lower1
  · refine Table.row (y := y) (w := smallWeight)
      (Table.szero (x := y)) (Table.stwo (x := y/2) (by linarith) (by linarith))
      (Table.szero (x := y/3)) (Table.szero (x := y/4))
      (Table.szero (x := y/5)) (Table.szero (x := y/6)) (by norm_num)
  rcases le_or_gt y (4) with upper | lower2
  · refine Table.row (y := y) (w := smallWeight)
      (Table.szero (x := y)) (Table.sone (x := y/2) (by linarith) (by linarith))
      (Table.stwo (x := y/3) (by linarith) (by linarith)) (Table.szero (x := y/4))
      (Table.szero (x := y/5)) (Table.szero (x := y/6)) (by norm_num)
  refine Table.row (y := y) (w := smallWeight)
    (Table.szero (x := y)) (Table.szero (x := y/2))
    (Table.stwo (x := y/3) (by linarith) (by linarith)) (Table.stwo (x := y/4) (by linarith) (by linarith))
    (Table.szero (x := y/5)) (Table.szero (x := y/6)) (by norm_num)

set_option maxHeartbeats 2400000 in
theorem small_last {y : ℝ} (hy : 9/2 < y) (hu : y ≤ 5) :
    5/6 ≤ ∑ m ∈ Finset.range 7, smallWeight (y/m)/m := by
  refine Table.row (y := y) (w := smallWeight)
    (Table.szero (x := y)) (Table.szero (x := y/2))
    (Table.sone (x := y/3) (by linarith) (by linarith)) (Table.stwo (x := y/4) (by linarith) (by linarith))
    (Table.szero (x := y/5)) (Table.szero (x := y/6)) (by norm_num)
#print axioms table_bound
#print axioms table_gap
#print axioms small_table
#print axioms small_last
end Multiples

