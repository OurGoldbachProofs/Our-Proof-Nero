import Mathlib

namespace Q484.Crystal

variable {F ι : Type*} [Field F]

theorem trace_unique_pole {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) (s : Finset ι) (f : ι → F) (j : ι) (hj : j ∈ s)
    (hp : 1 < v (f j)) (hr : ∀ i ∈ s, i ≠ j → v (f i) ≤ 1) :
    v (∑ i ∈ s, f i) = v (f j) := by
  classical
  apply v.map_sum_eq_of_lt hj
  intro i hi
  obtain ⟨his, hij⟩ := Finset.mem_sdiff.mp hi
  exact lt_of_le_of_lt (hr i his (by simpa using hij)) hp

theorem trace_order_at_pole (v : AddValuation F (WithTop ℤ))
    (s : Finset ι) (f : ι → F) (j : ι) (hj : j ∈ s)
    (hp : v (f j) < 0) (hr : ∀ i ∈ s, i ≠ j → 0 ≤ v (f i)) :
    v (∑ i ∈ s, f i) = v (f j) := by
  classical
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem hj]
  apply AddValuation.map_add_eq_of_lt_left
  refine lt_of_lt_of_le hp (AddValuation.map_le_sum v ?_)
  intro i hi
  obtain ⟨his, hij⟩ := Finset.mem_sdiff.mp hi
  exact hr i his (by simpa using hij)

variable {H : Type*} [Group H] [Fintype H] [MulSemiringAction H F]

theorem trace_translate_invariant (x : F) (g : H) :
    g • (∑ h : H, h • x) = ∑ h : H, h • x := by
  rw [Finset.smul_sum]
  simp_rw [smul_smul]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun h : H => h • x)

theorem trace_orders_two_three (v : AddValuation F (WithTop ℤ)) (x y : F)
    (j : H) (hx : v (j • x) = ((-2 : ℤ) : WithTop ℤ))
    (hy : v (j • y) = ((-3 : ℤ) : WithTop ℤ))
    (hr : ∀ h : H, h ≠ j → 0 ≤ v (h • x) ∧ 0 ≤ v (h • y)) :
    v (∑ h : H, h • x) = ((-2 : ℤ) : WithTop ℤ) ∧
    v (∑ h : H, h • y) = ((-3 : ℤ) : WithTop ℤ) := by
  constructor
  · refine (trace_order_at_pole v Finset.univ (fun h : H => h • x) j
      (Finset.mem_univ _) ?_ (fun h _ hne => (hr h hne).1)).trans hx
    rw [hx]
    exact WithTop.coe_lt_coe.mpr (by decide : (-2 : ℤ) < 0)
  · refine (trace_order_at_pole v Finset.univ (fun h : H => h • y) j
      (Finset.mem_univ _) ?_ (fun h _ hne => (hr h hne).2)).trans hy
    rw [hy]
    exact WithTop.coe_lt_coe.mpr (by decide : (-3 : ℤ) < 0)

end Q484.Crystal
