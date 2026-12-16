import Mathlib

namespace Q484.Signed

theorem cyclotomic_bound (p : ℕ) {D M : Type*} [TopologicalSpace D] [CompactSpace D]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    (b : D → M) (cont : Continuous b) (torsion : ∀ g, ∃ n : ℕ, p ^ n • b g = 0) :
    ∃ n : ℕ, ∀ g, p ^ n • b g = 0 := by
  classical
  letI := (isCompact_range cont).finite_of_discrete.fintype
  have h : ∀ x : Set.range b, ∃ n : ℕ, p ^ n • x.val = 0 := by
    rintro ⟨_, g, rfl⟩
    exact torsion g
  choose e he using h
  refine ⟨Finset.univ.sup e, fun g => ?_⟩
  let x : Set.range b := ⟨b g, Set.mem_range_self g⟩
  have hle : e x ≤ Finset.univ.sup e := Finset.le_sup (f := e) (Finset.mem_univ x)
  change p ^ (Finset.univ.sup e) • x.val = 0
  rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, he x, smul_zero]

end Q484.Signed
