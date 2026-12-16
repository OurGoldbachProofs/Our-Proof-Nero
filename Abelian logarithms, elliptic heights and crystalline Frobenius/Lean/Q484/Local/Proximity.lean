import Q484.Local.Distance

namespace Q484.Local

variable {K I J W : Type*} [NormedField K]

private theorem certificate_small (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (T : Finset J) (f : J → K) (h : ∀ j ∈ T, ‖f j‖ < 1) :
    ‖∑ j ∈ T, f j‖ < 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert j T hj ih =>
    rw [Finset.sum_insert hj]
    exact (ultra _ _).trans_lt (max_lt (h j (by simp))
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk))))

/-- FW p.81 after evaluating the homogeneous certificate at a normalized
point. Repeated generators of the same divisor are allowed. A zero
hyperplane coordinate is treated as an actual pole. -/
theorem certificate_distance (R : Subring K) (hR : ∀ a : R, ‖(a : K)‖ ≤ 1)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (S : Finset I) (T : Finset J) (label : J → I) (hl : ∀ j ∈ T, label j ∈ S)
    (x : I → R) (a f : J → K) (u : K) (hu : ‖u‖ = 1)
    (cert : u = ∑ j ∈ T, a j * f j) (B C : ℝ)
    (ha : ∀ j ∈ T, ‖a j‖ ≤ Real.exp B)
    (hf : ∀ j ∈ T, ‖f j‖ ≤ Real.exp C * ‖(x (label j) : K)‖) :
    ∃ i ∈ S, Real.exp (-(B + C)) ≤ hyperplaneDistance R hR ultra (x i) := by
  by_contra! h
  rw [cert] at hu
  apply (ne_of_lt (certificate_small ultra T (fun j => a j * f j) ?_)) hu
  intro j hj
  have hx := h _ (hl j hj)
  rw [hyperplaneDistance_eq] at hx
  rw [norm_mul]
  refine (mul_le_mul (ha j hj) (hf j hj) (norm_nonneg _) (Real.exp_pos B).le).trans_lt ?_
  rw [← mul_assoc, ← Real.exp_add]
  exact (mul_lt_mul_of_pos_left hx (Real.exp_pos _)).trans_eq
    (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])

/-- A common local budget for all tuples. At most g rows can have
distance below the common threshold, including the rows at poles. -/
theorem tuple_distance_count [DecidableEq I] (L : Finset I) (g : ℕ)
    (cost : Finset I → ℝ) (dist : I → ℝ)
    (hc : ∀ S ∈ L.powersetCard (g+1), 0 ≤ cost S)
    (hit : ∀ S ∈ L.powersetCard (g+1), ∃ i ∈ S, Real.exp (-cost S) ≤ dist i) :
    (L.filter fun i => dist i < Real.exp (-(∑ S ∈ L.powersetCard (g+1), cost S))).card ≤ g := by
  by_contra! h
  let bad := L.filter fun i => dist i < Real.exp (-(∑ S ∈ L.powersetCard (g+1), cost S))
  have hp : 0 < (bad.powersetCard (g+1)).card := by
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos (Nat.succ_le_of_lt h)
  obtain ⟨S, hS⟩ := Finset.card_pos.mp hp
  obtain ⟨hs, he⟩ := Finset.mem_powersetCard.mp hS
  have hm : S ∈ L.powersetCard (g+1) :=
    Finset.mem_powersetCard.mpr ⟨hs.trans (Finset.filter_subset _ _), he⟩
  obtain ⟨i, hi, hd⟩ := hit S hm
  exact (Finset.mem_filter.mp (hs hi)).2.not_ge
    ((Real.exp_le_exp.mpr (neg_le_neg (Finset.single_le_sum hc hm))).trans hd)

theorem tuple_weighted_cost (L : Finset I) (g : ℕ) (places : Finset W)
    (weight : W → ℝ) (cost : W → Finset I → ℝ) (H : ℝ)
    (hh : ∀ S ∈ L.powersetCard (g+1), ∑ w ∈ places, weight w * cost w S ≤ H) :
    ∑ w ∈ places, weight w * (∑ S ∈ L.powersetCard (g+1), cost w S) ≤
      (Nat.choose L.card (g+1) : ℝ) * H := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum hh).trans (by simp [Finset.card_powersetCard])

end Q484.Local
