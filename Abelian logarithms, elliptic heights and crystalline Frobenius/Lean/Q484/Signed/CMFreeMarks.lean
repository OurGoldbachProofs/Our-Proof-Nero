import Q484.Rank.Tensor

namespace Q484.Signed
open Q484.Rank

theorem cm_free_marks {I G : Type*} [AddCommGroup G] (v : I → G)
    (hv : LinearIndependent ℚ (fun i => rationalTensor G (v i))) :
    ∀ a b w, w = v a ∨ w = v b ∨ w = v a + v b →
      ∀ m : ℕ, 0 < m → m • w ≠ 0 := by
  classical
  intro a b w hw m hm hmw
  have hz : rationalTensor G w = 0 :=
    (rationalTensor_eq_zero_iff w).mpr
      ⟨(m : ℤ), Int.ofNat_ne_zero.mpr hm.ne', by simpa using hmw⟩
  rcases hw with rfl | rfl | rfl
  · exact hv.ne_zero a hz
  · exact hv.ne_zero b hz
  · rw [map_add] at hz
    have hi : Function.Injective
        (Finsupp.linearCombination ℚ (fun i => rationalTensor G (v i))) := hv
    have h : Finsupp.single a (1 : ℚ) + Finsupp.single b 1 = 0 := by
      apply hi
      rw [map_add,Finsupp.linearCombination_single,Finsupp.linearCombination_single,
        one_smul,one_smul,map_zero]
      exact hz
    have he := DFunLike.congr_fun h a
    by_cases hab : b = a <;> norm_num [Finsupp.single_apply,hab] at he

theorem cm_free_marks_family {I : Type*} {A ι : I → Type*} [∀ i, AddCommGroup (A i)]
    (v : ∀ i, ι i → A i)
    (hv : ∀ i, LinearIndependent ℚ (fun j => rationalTensor (A i) (v i j))) :
    ∀ i a b w, w = v i a ∨ w = v i b ∨ w = v i a + v i b →
      ∀ m : ℕ, 0 < m → m • w ≠ 0 :=
  fun i => cm_free_marks (v i) (hv i)

end Q484.Signed
