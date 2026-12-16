import Q484.Readout.JetConvolution

namespace Q484.PositiveSection

open Q484.Readout
attribute [local instance] Q484.Readout.jetAntidiagonal

variable {d : ℕ} {F : Type} [Field F]

theorem zeroJetConvShift (s : Fin d → ℕ) (a b : (Fin d → ℕ) → F) (k : Fin d → ℕ) :
    jetConvolution (fun i => if s ≤ i then a (i-s) else 0) b k =
      if s ≤ k then jetConvolution a b (k-s) else 0 := by
  unfold jetConvolution
  by_cases h : s ≤ k
  · rw [ite_eq_left h]
    simp only [ite_mul, zero_mul, ← Finset.sum_filter]
    refine Finset.sum_bij' (fun x _ => (x.1 - s, x.2)) (fun y _ => (y.1 + s, y.2))
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx, hs⟩ := Finset.mem_filter.mp hx
      have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
      refine add_right_cancel (show x.1 - s + x.2 + s = k - s + s from ?_)
      calc
        x.1 - s + x.2 + s = x.1 - s + s + x.2 := add_right_comm _ _ _
        _ = k - s + s := by rw [tsub_add_cancel_of_le hs, he, tsub_add_cancel_of_le h]
    · intro y hy
      have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
      refine Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_, le_add_self⟩
      change y.1 + s + y.2 = k
      rw [add_right_comm, he, tsub_add_cancel_of_le h]
    · intro x hx
      exact Prod.ext (tsub_add_cancel_of_le (Finset.mem_filter.mp hx).2) rfl
    · intro y _
      exact Prod.ext (add_tsub_cancel_right y.1 s) rfl
    · intro x _
      rfl
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro x hx
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hs : ¬ s ≤ x.1 := fun hs => h (hs.trans (le_self_add.trans_eq he))
    simp only [ite_eq_right hs, zero_mul]

theorem zeroJetConvComm (a b : (Fin d → ℕ) → F) :
    jetConvolution a b = jetConvolution b a := by
  funext k
  unfold jetConvolution
  refine Finset.sum_bij' (fun x _ => x.swap) (fun x _ => x.swap)
    ?_ ?_ (fun x _ => rfl) (fun x _ => rfl) (fun x _ => mul_comm _ _)
  all_goals
    intro x hx
    apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
    exact (add_comm x.2 x.1).trans (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)

end Q484.PositiveSection
