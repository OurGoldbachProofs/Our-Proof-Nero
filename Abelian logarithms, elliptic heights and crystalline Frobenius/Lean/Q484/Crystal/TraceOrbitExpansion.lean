import Mathlib

namespace Q484.Crystal

variable {L U : Type*} [Field L] [Field U] [Algebra L U]

theorem trace_orbit_negative_coeff (H : Type*) [Group H] [Fintype H] [MulSemiringAction H U]
    (f : U →ₐ[L] LaurentSeries L) (x : U)
    (hr : ∀ h : H, h ≠ 1 → 0 ≤ (f (h • x)).order) (i : ℤ) (hi : i < 0) :
    (f (∑ h : H, h • x)).coeff i = (f x).coeff i := by
  classical
  rw [map_sum, HahnSeries.coeff_sum, Finset.sum_eq_single (1 : H)]
  · rw [one_smul]
  · exact fun h _ hne => HahnSeries.coeff_eq_zero_of_lt_order (hi.trans_le (hr h hne))
  · simp

theorem trace_orbit_expansion (K : Subfield L) (H : Type*) [Group H] [Fintype H]
    [MulSemiringAction H U] (f : U →ₐ[L] LaurentSeries L) (x : U) (n : ℕ)
    (hn : 0 < n) (hx : (f x).order = -(n : ℤ))
    (hr : ∀ h : H, h ≠ 1 → 0 ≤ (f (h • x)).order)
    (hk : ∀ h : H, ∀ i : ℤ, (f (h • x)).coeff i ∈ K) :
    (f (∑ h : H, h • x)).order = -(n : ℤ) ∧
    (f (∑ h : H, h • x)).coeff (-(n : ℤ)) = (f x).coeff (-(n : ℤ)) ∧
    ∀ i : ℤ, (f (∑ h : H, h • x)).coeff i ∈ K := by
  have hn' : -(n : ℤ) < 0 := by omega
  have hc := trace_orbit_negative_coeff H f x hr _ hn'
  refine ⟨?_, hc, ?_⟩
  · have nx : f x ≠ 0 := by
      intro hz
      rw [hz, HahnSeries.order_zero] at hx
      omega
    have nz : (f (∑ h : H, h • x)).coeff (-(n : ℤ)) ≠ 0 := by
      rw [hc, ← hx]
      exact HahnSeries.coeff_order_eq_zero.not.mpr nx
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero nz)
      ((HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero nz)).mpr ?_)
    intro i hi
    rw [trace_orbit_negative_coeff H f x hr i (hi.trans hn')]
    exact HahnSeries.coeff_eq_zero_of_lt_order (hi.trans_eq hx.symm)
  · intro i
    rw [map_sum, HahnSeries.coeff_sum]
    exact K.sum_mem fun h _ => hk h i

end Q484.Crystal
