import Q484.Mixed.Units

namespace Q484.Mixed
open IntermediateField

/-- The ambient completion need not be locally compact. The finitely
many integral elements generate a finite extension of the local field. -/
theorem finite_local_unit_power {T F : Type} [Fintype T] [NormedField F]
    (B : Type) [NontriviallyNormedField B] [ProperSpace B] [NormedAlgebra B F]
    (a : T → F) (ha : ∀ i, IsIntegral B (a i)) (hu : ∀ i, ‖a i‖ = 1)
    (d : ℕ) (hd : 0 < d) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ d ∣ n ∧ ∀ i, ‖a i ^ n - 1‖ < ε := by
  classical
  have finite (s : Finset T) :
      FiniteDimensional B (IntermediateField.adjoin B (a '' (s : Set T))) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty]
      exact (IntermediateField.botEquiv B F).symm.toLinearEquiv.finiteDimensional
    | @insert i s his ih =>
      rw [Finset.coe_insert, Set.image_insert_eq, ← Set.singleton_union,
        IntermediateField.adjoin_union]
      letI := IntermediateField.adjoin.finiteDimensional (ha i)
      exact IntermediateField.finiteDimensional_sup _ _
  let M := IntermediateField.adjoin B (Set.range a)
  have eq : a '' (↑(Finset.univ : Finset T) : Set T) = Set.range a := by
    ext y
    simp
  letI : FiniteDimensional B M := by
    unfold M
    rw [← eq]
    exact finite _
  letI := FiniteDimensional.proper B M
  let x (i : T) : M := ⟨a i, IntermediateField.subset_adjoin B _ (Set.mem_range_self i)⟩
  obtain ⟨n, hn, hd', close⟩ := exists_common_unit_power x (fun i => hu i) d hd ε hε
  refine ⟨n, hn, hd', ?_⟩
  intro i
  have h : ‖M.val (x i ^ n - 1)‖ < ε := close i
  rw [map_sub, map_pow, map_one] at h
  exact h

end Q484.Mixed
