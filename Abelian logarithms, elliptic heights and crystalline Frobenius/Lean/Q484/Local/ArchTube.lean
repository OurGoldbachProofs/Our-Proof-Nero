import Q484.Local.Boundary

namespace Q484.Local
open MeasureTheory
open scoped ENNReal

variable {X I : Type*} [MeasurableSpace X]

/-- Packing bound for half-open cells. No regularity of the enclosing
tube is needed, and the cells need not exhaust the ambient torus. -/
lemma arch_cell_packing (μ : Measure X) (cell : I → Set X)
    (hm : ∀ i, MeasurableSet (cell i))
    (hd : ∀ i j, i ≠ j → Disjoint (cell i) (cell j))
    (v : ℝ≥0∞) (hv : ∀ i, v ≤ μ (cell i))
    (s : Finset I) (tube : Set X) (ht : ∀ i ∈ s, cell i ⊆ tube) :
    (s.card : ℝ≥0∞) * v ≤ μ tube := by
  classical
  have pack : (s.card : ℝ≥0∞) * v ≤ μ (⋃ i ∈ s, cell i) := by
    clear ht
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have dis : Disjoint (⋃ j ∈ s, cell j) (cell i) := by
        apply Set.disjoint_left.mpr
        intro x hx hxi
        obtain ⟨j,hj,hxj⟩ := Set.mem_iUnion₂.mp hx
        exact Set.disjoint_left.mp (hd j i (by rintro rfl; contradiction)) hxj hxi
      have eq : (⋃ j ∈ insert i s, cell j) = (⋃ j ∈ s, cell j) ∪ cell i := by
        ext x
        simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union]
        grind
      rw [eq, measure_union dis (hm i), Finset.card_insert_of_notMem hi,
        Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact add_le_add ih (hv i)
  exact pack.trans (measure_mono (Set.iUnion₂_subset ht))

/-- L862–866. A marked grid point can move by δ, then its cell adds ρ.
A Lipschitz section norm therefore requires only a widened sublevel set. -/
theorem arch_tube_count [PseudoMetricSpace X] (μ : Measure X)
    (cell : I → Set X) (grid : I → X)
    (hm : ∀ i, MeasurableSet (cell i))
    (hd : ∀ i j, i ≠ j → Disjoint (cell i) (cell j))
    (v : ℝ≥0∞) (hv : ∀ i, v ≤ μ (cell i))
    (f : X → ℝ) (L ρ δ η : ℝ) (hL : 0 ≤ L)
    (hlip : ∀ x y, f x - f y ≤ L * dist x y)
    (hcell : ∀ i x, x ∈ cell i → dist x (grid i) ≤ ρ)
    (s : Finset I) (hs : ∀ i ∈ s, ∃ y, dist (grid i) y ≤ δ ∧ f y ≤ η) :
    (s.card : ℝ≥0∞) * v ≤ μ {x | f x ≤ η + L * (ρ + δ)} := by
  apply arch_cell_packing μ cell hm hd v hv s
  intro i hi x hx
  obtain ⟨y, hy, fy⟩ := hs i hi
  have h := (dist_triangle x (grid i) y).trans (add_le_add (hcell i x hx) hy)
  change f x ≤ η + L * (ρ + δ)
  linarith only [fy, (hlip x y).trans (mul_le_mul_of_nonneg_left h hL)]

/-- Convert a discarded column fraction into the corresponding rank cost. -/
theorem arch_tube_rank {K J : Type*} [Field K] [Fintype I] [Fintype J]
    (A : Matrix J I K) (s : Finset I) (hs : ∀ i ∉ s, ∀ j, A j i = 0)
    (v V : ℝ≥0∞) (h : (s.card : ℝ≥0∞) * v ≤ V) :
    (A.rank : ℝ≥0∞) * v ≤ V := by
  have hr : (A.rank : ℝ≥0∞) ≤ s.card := by exact_mod_cast offBox_rank A s hs
  exact (mul_le_mul_of_nonneg_right hr (bot_le : (0 : ℝ≥0∞) ≤ v)).trans h

end Q484.Local
