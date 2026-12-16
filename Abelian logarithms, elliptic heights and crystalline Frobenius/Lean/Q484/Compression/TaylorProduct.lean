import Q484.Compression.TaylorBounds
import Q484.Compression.ProductMatrix

namespace Q484.Compression

variable {J G : Type*} [Fintype J] [DecidableEq J] [DecidableEq G] {m : ℕ}

theorem taylor_product_entry (w : J → G → Fin m → ℂ) (x y : J → G × Fin m) :
    piMatrix (fun j => truncatedProductMatrix (w j)) x y =
      if (fun j => (x j).1) = (fun j => (y j).1) ∧
          (fun j => (y j).2) ≤ (fun j => (x j).2) then
        ∏ j, w j (x j).1 ⟨(x j).2.val - (y j).2.val,
          lt_of_le_of_lt (Nat.sub_le _ _) (x j).2.isLt⟩
      else 0 := by
  classical
  rw [piMatrix_apply]
  split
  · rename_i h
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj : (x j).1 = (y j).1 ∧ (y j).2.val ≤ (x j).2.val := ⟨congrFun h.1 j, h.2 j⟩
    rw [truncatedProductMatrix_entry, ite_eq_left hj]
  · rename_i h
    have bad : ∃ j, ¬ ((x j).1 = (y j).1 ∧ (y j).2.val ≤ (x j).2.val) := by
      by_contra! hh
      exact h ⟨funext fun j => (hh j).1, fun j => (hh j).2⟩
    obtain ⟨j,hj⟩ := bad
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [truncatedProductMatrix_entry, ite_eq_right hj]

theorem taylor_product_factor [AddCommGroup G] (c : J → ℂ) (χ : J → AddChar G ℂ)
    (z : J → ℂ) (x y : J → G × Fin m) :
    piMatrix (fun j => truncatedProductMatrix (m := m)
      (fun g i => c j * χ j g * z j ^ i.val / (i.val.factorial : ℂ))) x y =
      if (fun j => (x j).1) = (fun j => (y j).1) ∧
          (fun j => (y j).2) ≤ (fun j => (x j).2) then
        (∏ j, c j * χ j (x j).1) *
        ∏ j, z j ^ ((x j).2.val - (y j).2.val) /
          (((x j).2.val - (y j).2.val).factorial : ℂ)
      else 0 := by
  rw [taylor_product_entry]
  split
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact mul_div_assoc _ _ _
  · rfl

end Q484.Compression

