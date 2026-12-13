import MultDefs
open Set MeasureTheory
namespace Multiples
set_option maxHeartbeats 2400000
private structure Length (S : Set ℝ) (l : ℝ) : Prop where
  meas : MeasurableSet S
  nonneg : 0 ≤ l
  vol : volume S = ENNReal.ofReal l

private theorem Length.join {S U : Set ℝ} {l r : ℝ}
    (h : Length S l) (k : Length U r) (dis : Disjoint S U) :
    Length (S ∪ U) (l+r) := by
  refine ⟨h.meas.union k.meas, add_nonneg h.nonneg k.nonneg, ?_⟩
  rw [measure_union dis k.meas,h.vol,k.vol,ENNReal.ofReal_add h.nonneg k.nonneg]

private theorem Length.remove {S U : Set ℝ} {l r : ℝ}
    (h : Length S l) (k : Length U r) (sub : U ⊆ S) (le : r ≤ l) :
    Length (S \ U) (l-r) := by
  refine ⟨h.meas.diff k.meas, sub_nonneg.mpr le, ?_⟩
  rw [measure_sdiff sub k.meas.nullMeasurableSet (by rw [k.vol]; finiteness),h.vol,k.vol,
    ENNReal.ofReal_sub _ k.nonneg]

private theorem segment (a b : ℝ) (h : a ≤ b) : Length (Ioo a b) (b-a) :=
  ⟨measurableSet_Ioo, sub_nonneg.mpr h,Real.volume_Ioo⟩

private theorem clip (a b u v c : ℝ) (hc : 0 < c)
    (e : b-a = (v-u)*c) : Length (Ioo a b) (max (v-u) 0 * c) := by
  refine ⟨measurableSet_Ioo, mul_nonneg (le_max_right _ _) hc.le, ?_⟩
  rw [Real.volume_Ioo,e]
  rcases le_total (v-u) 0 with neg|pos
  · rw [max_eq_right neg,zero_mul, ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg neg hc.le),
      ENNReal.ofReal_zero]
  · rw [max_eq_left pos]

private theorem base_length : Length baseSet (19/12) := by
  have a := segment (5/3) (9/4) (by norm_num)
  have b := segment (5/2) 3 (by norm_num)
  have c := segment (9/2) 5 (by norm_num)
  have h := (a.join b (by rw [Set.disjoint_left]; intro x hx hy; linarith [hx.2, hy.1])).join c
    (by rw [Set.disjoint_left]; intro x hx hy; rcases hx with h|h <;> linarith [h.2,hy.1])
  convert h using 1 <;> norm_num [baseSet]

theorem volume_baseSet : volume baseSet = ENNReal.ofReal (19/12) := base_length.vol

theorem first_measure {T : ℝ} (ht : T ≤ 5) :
    MeasurableSet (firstExchange T) ∧
    volume (firstExchange T) = ENNReal.ofReal (3/2 + max (T - 9/2) 0 / 6) := by
  have a := clip (9/2/2) (T/2) (9/2) T (1/2) (by norm_num) (by ring)
  have b := clip (9/2/3) (T/3) (9/2) T (1/3) (by norm_num) (by ring)
  have c := clip (9/2) T (9/2) T 1 (by norm_num) (by ring)
  have ab := a.join b (by rw [Set.disjoint_left]; intro x hx hy; linarith [hx.1,hy.2])
  have upper : max (T - 9/2) 0 ≤ 1/2 := max_le (by linarith) (by norm_num)
  have left := (segment (3/2) 3 (by norm_num)).remove ab (by
    intro x hx; rcases hx with h|h <;> constructor <;> linarith [h.1,h.2]) (by linarith)
  have z := left.join c (by rw [Set.disjoint_left]; intro x hx hy; linarith [hx.1.2,hy.1])
  refine ⟨z.meas, z.vol.trans ?_⟩
  congr 1
  ring

theorem exchange_measure (T : ℝ) :
    MeasurableSet (exchange T) ∧
    volume (exchange T) = ENNReal.ofReal (19/12 + max (min T (27/4) - 20/3) 0 / 60) := by
  let L := min T (27/4)
  have lt : L ≤ 27/4 := min_le_right _ _
  have a := clip (20/3/4) (L/4) (20/3) L (1/4) (by norm_num) (by ring)
  have b := clip (20/3/3) (L/3) (20/3) L (1/3) (by norm_num) (by ring)
  have c := clip (2*(20/3)/5) (2*L/5) (20/3) L (2/5) (by norm_num) (by ring)
  have d := clip (20/3) L (20/3) L 1 (by norm_num) (by ring)
  have ab := a.join b (by rw [Set.disjoint_left]; intro x hx hy; linarith [hx.2,hy.1])
  have abc := ab.join c (by
    rw [Set.disjoint_left]; intro x hx hy; rcases hx with h|h <;> linarith [h.2,hy.1])
  have upper : max (L - 20/3) 0 ≤ 1/12 := max_le (by linarith) (by norm_num)
  have left := base_length.remove abc (by
    intro x hx
    rcases hx with (h|h)|h
    · exact Or.inl (Or.inl ⟨by linarith [h.1],by linarith [h.2]⟩)
    · exact Or.inl (Or.inl ⟨by linarith [h.1],by linarith [h.2]⟩)
    · exact Or.inl (Or.inr ⟨by linarith [h.1],by linarith [h.2]⟩)) (by linarith)
  have z := left.join d (by
    rw [Set.disjoint_left]; intro x hx hy
    rcases hx.1 with (h|h)|h <;> linarith [h.2,hy.1])
  refine ⟨z.meas, z.vol.trans ?_⟩
  congr 1
  dsimp [L]
  ring
#print axioms exchange_measure
end Multiples
