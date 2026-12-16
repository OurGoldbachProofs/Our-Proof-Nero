import Q484.Mixed.Etale

namespace Q484.Mixed

theorem radical_degree {K Ω T : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [Fintype T] (D : IntermediateField K Ω) [FiniteDimensional K D]
    {N : ℕ} (hN : 0 < N) (a : T → Kˣ) (y : T → Ωˣ)
    (hy : ∀ i, (y i : Ω) ^ N = algebraMap K Ω (a i : K)) :
    let F := D ⊔ IntermediateField.adjoin K (Set.range (fun i => (y i : Ω)))
    FiniteDimensional K F ∧ Module.finrank K F ≤ Module.finrank K D * N ^ Fintype.card T := by
  classical
  let e := (Fintype.equivFin T).symm
  have hr : Set.range (fun k => (y (e k) : Ω)) = Set.range (fun i => (y i : Ω)) := by
    ext z
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨e k, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨e.symm i, congrArg (fun j => (y j : Ω)) (e.apply_symm_apply i)⟩
  have h := adjoin_nthRoots_degree hN (fun k => (a (e k) : K))
    (fun k => (y (e k) : Ω)) (fun k => hy (e k))
  rw [hr] at h
  obtain ⟨hfin, hdeg⟩ := h
  exact ⟨IntermediateField.finiteDimensional_sup _ _,
    (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ hdeg)⟩

end Q484.Mixed
