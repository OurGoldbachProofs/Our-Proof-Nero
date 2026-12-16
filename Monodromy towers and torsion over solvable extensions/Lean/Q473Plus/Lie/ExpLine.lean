import Q473Plus.Lie.LineComparison

namespace Q473Plus.Lie
open NormedSpace
variable {p : ℕ} [Fact p.Prime] {A K V : Type}
    [NormedRing A] [NormedAlgebra ℚ_[p] A] [CompleteSpace A]
    [FiniteDimensional ℚ_[p] A] [Algebra ℚ A]
    [Field K] [Algebra ℚ_[p] K] [AddCommGroup V] [Module K V]

theorem exp_line (E : A →+* Module.End K V)
    (scalar : ∀ c : ℚ_[p], E (algebraMap ℚ_[p] A c) =
      algebraMap K (Module.End K V) (algebraMap ℚ_[p] K c))
    (x : V) (y : A) (hy : ∃ c : K, E y x = c • x) :
    ∃ c : K, E (exp y) x = c • x := by
  let S : Subalgebra ℚ_[p] A :=
    { carrier := {a | ∃ c : K, E a x = c • x}
      zero_mem' := ⟨0,by simp⟩
      one_mem' := ⟨1,by simp⟩
      add_mem' := by
        rintro a b ⟨c,hc⟩ ⟨d,hd⟩
        exact ⟨c+d,by rw [map_add,LinearMap.add_apply,hc,hd,add_smul]⟩
      mul_mem' := by
        rintro a b ⟨c,hc⟩ ⟨d,hd⟩
        exact ⟨d*c,by rw [map_mul,mul_apply_eq_comp,hd,map_smul,hc,mul_smul]⟩
      algebraMap_mem' := by
        intro c
        refine ⟨algebraMap ℚ_[p] K c,?_⟩
        rw [scalar]
        rfl }
  have closed : IsClosed (S : Set A) := S.toSubmodule.closed_of_finiteDimensional
  exact show exp y ∈ S from exp_mem (R := ℚ_[p]) closed (show y ∈ S from hy)
end Q473Plus.Lie
