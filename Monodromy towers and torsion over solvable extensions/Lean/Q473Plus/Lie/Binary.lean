import Q473Plus.Lie.LiftTree

namespace Q473Plus.Lie.Greenberg

variable {X R : Type*} [CommRing R] [IsDomain R]

def binary (c : ℕ) (T U : Tree) : Tree := .radical 1 0 c ![T,U]

theorem valid_binary (p : R) (near : ℕ → X → X → Prop) (F : Set (X → R))
    (a b : X → R) (T U : Tree) (c : ℕ) (u : R) (hu : ¬ p^(c+1) ∣ u)
    (h : (fun x => u * (a x * b x)) ∈ Ideal.span F)
    (ht : Valid p near T (insert a F)) (hs : Valid p near U (insert b F)) :
    Valid p near (binary c T U) F := by
  rw [binary,Valid]
  refine ⟨![insert a F,insert b F],?_,?_,?_⟩
  · intro i
    fin_cases i <;> exact Set.subset_insert _ _
  · intro f hf
    refine ⟨u,hu,?_⟩
    have eq : (fun x => u * (∏ i, f i x)^(0+1)) =
        (fun _ : X => u) * (f 0 * f 1) := by
      funext x
      simp [Fin.prod_univ_two]
    rw [eq]
    have h₀ : f 0 ∈ insert a F := hf 0
    have h₁ : f 1 ∈ insert b F := hf 1
    rcases Set.mem_insert_iff.mp h₀ with h₀ | h₀
    · rcases Set.mem_insert_iff.mp h₁ with h₁ | h₁
      · rw [h₀,h₁]
        exact h
      · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span h₁))
    · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span h₀))
  · intro i
    fin_cases i
    · exact ht
    · exact hs

end Q473Plus.Lie.Greenberg
