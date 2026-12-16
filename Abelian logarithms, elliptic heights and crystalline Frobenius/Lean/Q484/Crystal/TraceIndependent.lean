import Mathlib

namespace Q484.Crystal

variable (K : Type*) [Field K] {F : Type*} [Field F] [Algebra K F]
    (v : AddValuation F (WithTop ℤ))
    (hc : ∀ a : K, a ≠ 0 → v (algebraMap K F a) = 0)

include hc in
theorem independent_of_distinct_orders {ι : Type*} [Fintype ι]
    (f : ι → F) (d : ι → ℤ) (hd : Function.Injective d)
    (hf : ∀ i, v (f i) = (d i : WithTop ℤ)) :
    LinearIndependent K f := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c he i
  by_contra hi
  let s := Finset.univ.filter (fun j => c j ≠ 0)
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image s d hs
  have ord (a : ι) (ha : c a ≠ 0) : v (c a • f a) = (d a : WithTop ℤ) := by
    rw [Algebra.smul_def, v.map_mul, hc _ ha, zero_add, hf]
  have hjv := ord j (Finset.mem_filter.mp hj).2
  have hsum : v (∑ a, c a • f a) = v (c j • f j) := by
    rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ j)]
    apply AddValuation.map_add_eq_of_lt_left
    rw [hjv]
    refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (show d j < d j + 1 by omega))
      (AddValuation.map_le_sum v ?_)
    intro a ha
    by_cases hca : c a = 0
    · rw [hca, zero_smul, v.map_zero]
      exact le_top
    rw [ord a hca]
    have ha' : a ≠ j := by simpa using (Finset.mem_sdiff.mp ha).2
    have hle := hmin a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca⟩)
    have hne : d a ≠ d j := fun e => ha' (hd e)
    exact WithTop.coe_le_coe.mpr (by omega)
  rw [he, v.map_zero, hjv] at hsum
  simp at hsum

include hc in
theorem trace_independent (X Y : F)
    (hx : v X = ((-2 : ℤ) : WithTop ℤ)) (hy : v Y = ((-3 : ℤ) : WithTop ℤ)) :
    LinearIndependent K ![X * Y, -X ^ 2, Y, -X, -1] := by
  apply independent_of_distinct_orders K v hc _ ![-5,-4,-3,-2,0]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij
  · intro i
    fin_cases i
    · change v (X * Y) = ((-5 : ℤ) : WithTop ℤ)
      rw [v.map_mul, hx, hy, ← WithTop.coe_add]
      rfl
    · change v (-(X ^ 2)) = ((-4 : ℤ) : WithTop ℤ)
      rw [v.map_neg, sq, v.map_mul, hx, ← WithTop.coe_add]
      rfl
    · exact hy
    · exact (v.map_neg X).trans hx
    · exact (v.map_neg 1).trans v.map_one

end Q484.Crystal

