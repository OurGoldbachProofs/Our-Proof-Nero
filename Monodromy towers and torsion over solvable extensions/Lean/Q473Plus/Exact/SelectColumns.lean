import Mathlib
namespace Q473Plus.Exact
open Matrix
variable {N J K : Type} [Fintype N] [DecidableEq N] [Field K]
theorem select_columns (v : J → N → K) (full : Submodule.span K (Set.range v) = ⊤) :
    ∃ f : N → J, (Matrix.of fun i j => v (f j) i).det ≠ 0 := by
  classical
  have aux (s : Finset N) : ∃ A : Matrix N N K, A.det ≠ 0 ∧
      ∀ j ∈ s, ∃ k, ∀ i, A i j = v k i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by simp,by simp⟩
    | @insert j s hj ih =>
      obtain ⟨A,ha,hs⟩ := ih
      have ex : ∃ k, (A.updateCol j (v k)).det ≠ 0 := by
        by_contra! h
        let g := (LinearMap.proj j).comp (cramer A)
        have sub : Submodule.span K (Set.range v) ≤ LinearMap.ker g := by
          apply Submodule.span_le.mpr
          rintro _ ⟨k,rfl⟩
          exact h k
        rw [full] at sub
        have z := sub (show (fun i => A i j) ∈ (⊤ : Submodule K (N → K)) from trivial)
        change (A.updateCol j (fun i => A i j)).det = 0 at z
        apply ha
        convert z using 2
        ext i l
        by_cases e : l = j <;> simp [updateCol_apply,e]
      obtain ⟨k,hk⟩ := ex
      refine ⟨_,hk,?_⟩
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl|h
      · exact ⟨k,fun i => by simp⟩
      · obtain ⟨a,he⟩ := hs l h
        have ne : l ≠ j := by rintro rfl;contradiction
        exact ⟨a,fun i => by simp [updateCol_apply,ne,Ne.symm ne,he]⟩
  obtain ⟨A,ha,h⟩ := aux Finset.univ
  choose f hf using fun j => h j (Finset.mem_univ _)
  have eq : A = Matrix.of fun i j => v (f j) i := Matrix.ext fun i j => hf j i
  exact ⟨f,eq ▸ ha⟩
end Q473Plus.Exact
