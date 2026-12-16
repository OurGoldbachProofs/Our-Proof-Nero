import Q484.Stopping.Partition
import Q484.Stopping.Threshold

namespace Q484.Stopping
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] (C : I → Type)
  [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]

private theorem rectangle_mass (f : ∀ i, C i → ℝ) (s : Finset I) :
    (∑ z : ∀ i, C i, ∏ i ∈ s, f i (z i)) / (Fintype.card (∀ i, C i) : ℝ) =
    ∏ i ∈ s, ((∑ c, f i c) / (Fintype.card (C i) : ℝ)) := by
  let w : ∀ i, C i → ℝ := fun i c => if i ∈ s then f i c else 1
  have eq (z : ∀ i, C i) : (∏ i, w i (z i)) = ∏ i ∈ s, f i (z i) := by
    simp [w, ← Finset.prod_filter]
  simp_rw [← eq]
  rw [← Fintype.prod_sum w, Fintype.card_pi, Nat.cast_prod, ← Finset.prod_div_distrib]
  rw [← Finset.prod_subset (Finset.subset_univ s)
    (f := fun i => (∑ c, w i c) / (Fintype.card (C i) : ℝ))
    (by intro i _ hi; simp [w, hi, Fintype.card_ne_zero])]
  exact Finset.prod_congr rfl fun i hi => by simp [w, hi]

private theorem grouped_mass {G : Type} (block : G → Finset I)
    (disj : Pairwise (fun g h => Disjoint (block g) (block h)))
    (f : ∀ i, C i → ℝ) (groups : Finset G) (s : Finset I)
    (sep : ∀ g ∈ groups, Disjoint s (block g)) :
    (∑ z : ∀ i, C i, (∏ i ∈ s, f i (z i)) *
      ∏ g ∈ groups, (1 - ∏ i ∈ block g, f i (z i))) /
       (Fintype.card (∀ i, C i) : ℝ) =
    (∏ i ∈ s, ((∑ c, f i c) / (Fintype.card (C i) : ℝ))) *
      ∏ g ∈ groups, (1 - ∏ i ∈ block g, ((∑ c, f i c) / (Fintype.card (C i) : ℝ))) := by
  induction groups using Finset.induction_on generalizing s with
  | empty => simpa using rectangle_mass C f s
  | @insert g groups hg ih =>
    have h := sep g (Finset.mem_insert_self _ _)
    have h₁ := ih s (fun i hi => sep i (Finset.mem_insert_of_mem hi))
    have h₂ := ih (s ∪ block g) (by
      intro i hi
      exact Finset.disjoint_union_left.mpr ⟨sep i (Finset.mem_insert_of_mem hi),
        disj (by rintro rfl; contradiction)⟩)
    simp only [Finset.prod_union h] at h₂
    simp only [Finset.prod_insert hg, ← mul_assoc, mul_sub, mul_one, sub_mul,
      Finset.sum_sub_distrib, sub_div]
    rw [h₁, h₂]

theorem independent_success_threshold (t : Finset I) (good : ∀ i, C i → Prop)
    (ℓ : I → ℕ) {r k : ℕ} {b x c a D : ℝ} (size : r * k ≤ t.card)
    (low : ∀ i ∈ t, b ≤ 1 / (ℓ i : ℝ))
    (single : ∀ i ∈ t, 1 / (ℓ i : ℝ) ≤
      ((Finset.univ.filter (good i)).card : ℝ) / Fintype.card (C i))
    (h0 : 0 ≤ x) (h1 : x ≤ 1) (hx : x ≤ k * b)
    (budget : c * D ^ (-a / 2) ≤ (x / 2) ^ r) :
    successThreshold c a D (Fintype.card (∀ i, C i)) ≤
      (Finset.univ.filter (fun z : ∀ i, C i =>
        r ≤ (t.filter (fun i => good i (z i))).card)).card := by
  let p (i : I) := ((Finset.univ.filter (good i)).card : ℝ) / Fintype.card (C i)
  have hp (i : I) : p i ≤ 1 := by
    unfold p
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card (C i)), one_mul]
    exact_mod_cast Finset.card_le_univ (Finset.univ.filter (good i))
  obtain ⟨block, sub, _, disj, prob⟩ := partition_success_lower t size p hp
    (fun i hi => (low i hi).trans (single i hi)) h0 h1 hx
  let miss : ∀ i, C i → ℝ := fun i z => if good i z then 0 else 1
  have avg (i : I) : (∑ z, miss i z) / (Fintype.card (C i) : ℝ) = 1 - p i := by
    have eq (z : C i) : miss i z = 1 - (if good i z then 1 else 0 : ℝ) := by
      by_cases h : good i z <;> simp [miss, h]
    simp_rw [eq]
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, sub_div]
    simp [p, Fintype.card_ne_zero]
  have mass := grouped_mass C block disj miss Finset.univ ∅ (by simp)
  simp only [Finset.prod_empty, one_mul, avg] at mass
  apply successThreshold_le Fintype.card_pos
  refine (budget.trans prob).trans ?_
  rw [← mass]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Finset.sum_boole]
  refine Finset.sum_le_sum ?_
  intro z _
  by_cases all : ∀ g, ∃ i ∈ block g, good i (z i)
  · choose w hw hit using all
    have inj : Function.Injective w := by
      intro g h he
      by_contra hn
      exact Finset.disjoint_left.mp (disj hn) (hw g) (he.symm ▸ hw h)
    have count : r ≤ (t.filter (fun i => good i (z i))).card := by
      have incl : Finset.univ.image w ⊆ t.filter (fun i => good i (z i)) := by
        intro i hi
        obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_filter.mpr ⟨sub g (hw g), hit g⟩
      simpa [Finset.card_image_of_injective _ inj] using Finset.card_le_card incl
    have zero (g : Fin r) : (∏ i ∈ block g, miss i (z i)) = 0 :=
      Finset.prod_eq_zero (hw g) (by simp [miss, hit g])
    simp [zero, count]
  · push_neg at all
    obtain ⟨g, hg⟩ := all
    have one : (∏ i ∈ block g, miss i (z i)) = 1 :=
      Finset.prod_eq_one (fun i hi => by simp [miss, hg i hi])
    rw [Finset.prod_eq_zero (Finset.mem_univ g) (by rw [one, sub_self])]
    split <;> norm_num

end Q484.Stopping
