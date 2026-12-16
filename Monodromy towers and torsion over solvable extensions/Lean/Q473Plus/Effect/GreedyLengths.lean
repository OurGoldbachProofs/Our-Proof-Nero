import Q473Plus.Effect.GreedyMinima

namespace Q473Plus.Effect.RankTables
variable {r : ℕ} {L V : Type*} [AddCommGroup L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem greedy_lengths (j : L →+ V) (v : Fin r → L)
    (h : ∀ i, j (v i) ∉ Submodule.span ℝ (j '' (v '' Set.Iio i)) ∧
      ∀ x, j x ∉ Submodule.span ℝ (j '' (v '' Set.Iio i)) → ‖j (v i)‖ ≤ ‖j x‖) :
    ∃ μ : ℕ → ℝ, Monotone μ ∧ (∀ i < r, 0 < μ i) ∧ ∀ i, ‖j (v i)‖ = μ i.val := by
  have mono : Monotone (fun i => ‖j (v i)‖) := by
    intro s t hst
    apply (h s).2
    intro hs
    exact (h t).1 (Submodule.span_mono
      (Set.image_mono (Set.image_mono (Set.Iio_subset_Iio hst))) hs)
  by_cases hr : 0 < r
  · let f : ℕ → Fin r := fun n => ⟨min n (r-1),by omega⟩
    have hf (i : Fin r) : f i.val = i := Fin.ext (min_eq_left (by omega))
    refine ⟨fun n => ‖j (v (f n))‖,mono.comp (show Monotone f from
      fun _ _ hab => min_le_min_right _ hab),?_,?_⟩
    · intro n _
      apply norm_pos_iff.mpr
      intro hz
      apply (h (f n)).1
      rw [hz]
      exact Submodule.zero_mem _
    · intro i
      exact congrArg (fun s => ‖j (v s)‖) (hf i).symm
  · exact ⟨fun _ => 0,monotone_const,fun i hi => by omega,fun i => False.elim (hr (Nat.zero_lt_of_lt i.isLt))⟩

end Q473Plus.Effect.RankTables


