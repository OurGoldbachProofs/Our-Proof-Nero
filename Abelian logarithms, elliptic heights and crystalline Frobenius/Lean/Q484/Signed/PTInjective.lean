import Mathlib

namespace Q484.Signed

variable {Λ A : Type*} [CommRing Λ] [IsDomain Λ] [AddCommGroup A] [Module Λ A]

omit [IsDomain Λ] in
theorem ptCokerAnnihilated (f : A →ₗ[Λ] Λ) (z : A) :
    ∀ q : Λ ⧸ LinearMap.range f, f z • q = 0 := by
  intro q
  obtain ⟨a, rfl⟩ := (LinearMap.range f).mkQ_surjective q
  rw [← map_smul]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨a • z, by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]⟩

/-- A nonzero Coleman functional on a torsion-free rank-one module has
    zero kernel and torsion cokernel. No freeness of the source is needed. -/
theorem ptInjective [Module.IsTorsionFree Λ A] (hr : Module.rank Λ A = 1)
    (f : A →ₗ[Λ] Λ) (z : A) (hz : f z ≠ 0) :
    Function.Injective f ∧ Module.IsTorsion Λ (Λ ⧸ LinearMap.range f) := by
  constructor
  · intro a b he
    by_contra hne
    have hn : a - b ≠ 0 := sub_ne_zero.mpr hne
    have hi : LinearIndependent Λ ![z, a - b] := by
      apply Fintype.linearIndependent_iff.mpr
      intro c hc i
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      have hm := congrArg f hc
      simp only [map_add, map_smul, map_sub, he, sub_self, mul_zero, add_zero,
        map_zero, smul_eq_mul] at hm
      have h₀ : c 0 = 0 := (mul_eq_zero.mp hm).resolve_right hz
      rw [h₀, zero_smul, zero_add] at hc
      have h₁ : c 1 = 0 := (smul_eq_zero.mp hc).resolve_right hn
      fin_cases i
      · exact h₀
      · exact h₁
    have hl := hi.cardinal_lift_le_rank
    simp [hr] at hl
  · intro q
    exact ⟨⟨f z, mem_nonZeroDivisors_of_ne_zero hz⟩, ptCokerAnnihilated f z q⟩

end Q484.Signed
