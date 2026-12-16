import Q484.Signed.CMMarkShearedCut

namespace Q484.Signed
variable {K X : Type} [NormedField K] [IsUltrametricDist K] [DecidableEq X]

/-- The matrix of the jet substitution is polynomial in the dilation.
At dilation one it is the identity on each retained coefficient. -/
theorem cm_sheared_jet_cut (S : Finset X) (a : ℕ → X → K)
    (W : X → X → ℕ → K) (J L : ℕ) {A B r : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ha : ∀ h t, t ∈ S → ‖a h t‖ ≤ A*r^h)
    (hw : ∀ t ∈ S, ∀ u ∈ S, ∀ k ≤ 2*J, ‖W t u k‖ ≤ B)
    (hid : ∀ t ∈ S, ∀ u ∈ S, (∑ k ∈ Finset.range (2*J+1), W t u k) =
      if t = u then 1 else 0)
    (u : X) (hu : u ∈ S) (v : K) (hs : HasSum (fun h => a h u) v) :
    ‖v - cmShearedCut (fun h k => ∑ t ∈ S, a h t * W t u k) J L‖ ≤
      A * B * r^(L+1-2*J) := by
  refine cm_sheared_cut_error _ J L (mul_nonneg hA hB) hr hr' ?_ ?_
  · intro h k hk
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro t ht
    rw [norm_mul,mul_right_comm A B]
    exact mul_le_mul (ha h t ht) (hw t ht u hu k hk) (norm_nonneg _) (by positivity)
  · apply hs.congr_fun
    intro h
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    rw [Finset.sum_eq_single_of_mem u hu]
    · rw [hid u hu u hu, ite_eq_left rfl, mul_one]
    · intro t ht hne
      rw [hid t ht u hu, ite_eq_right hne, mul_zero]

end Q484.Signed
