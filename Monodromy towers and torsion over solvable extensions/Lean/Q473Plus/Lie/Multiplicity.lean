import Q473Plus.Lie.BlockChange

namespace Q473Plus.Lie.Nearby
open Matrix
variable {I J B L : Type} [Field L] {m d : B → ℕ}
  (e : (Σ i, Fin (m i) × Fin (d i)) ≃ I)

noncomputable def blockVector (L : Type) [Field L] (i : B) (k : Fin (m i))
    (a : Fin (d i)) (t : I) : L := by
  classical
  exact if t = e ⟨i,k,a⟩ then 1 else 0

noncomputable def blockUnit (L : Type) [Field L] (i : B) (a b : Fin (d i)) :
    Matrix I I L :=
  ∑ k : Fin (m i), vecMulVec (blockVector e L i k a) (blockVector e L i k b)

theorem multiplicity_ge_two (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i)
    (S : Set (Matrix I I L))
    (units : ∀ i (a : Fin (d i)), blockUnit e L i a a ∈ S)
    (noRankOne : ∀ u v : I → L, vecMulVec u v ∈ S → vecMulVec u v = 0) :
    ∀ i, 2 ≤ m i := by
  intro i
  by_contra h
  let k : Fin (m i) := ⟨0,hm i⟩
  let a : Fin (d i) := ⟨0,hd i⟩
  have hu := units i a
  unfold blockUnit at hu
  rw [Finset.sum_eq_single k] at hu
  · have he := congrArg (fun X : Matrix I I L => X (e ⟨i,k,a⟩) (e ⟨i,k,a⟩))
      (noRankOne _ _ hu)
    simp [vecMulVec,blockVector] at he
  · intro l _ hl
    exact (hl (Fin.ext (by have := hm i; omega))).elim
  · simp

theorem commonRepeated_of_multiplicity (hm : ∀ i, 2 ≤ m i) (X : J → Matrix I I L)
    (off : ∀ (i j : B), i ≠ j → ∀ k l a b t, X t (e ⟨i,k,a⟩) (e ⟨j,l,b⟩) = 0)
    (cross : ∀ i (k l : Fin (m i)), k ≠ l → ∀ a b t, X t (e ⟨i,k,a⟩) (e ⟨i,l,b⟩) = 0)
    (same : ∀ i (k l : Fin (m i)) a b t,
      X t (e ⟨i,k,a⟩) (e ⟨i,k,b⟩) = X t (e ⟨i,l,a⟩) (e ⟨i,l,b⟩)) :
    CommonRepeated X := by
  intro x y
  obtain ⟨⟨i,k,a⟩,rfl⟩ := e.surjective x
  obtain ⟨⟨j,l,b⟩,rfl⟩ := e.surjective y
  by_cases h : i = j
  · subst j
    by_cases hkl : k = l
    · subst l
      obtain ⟨q,hq⟩ : ∃ q : Fin (m i), q ≠ k := by
        have hi := hm i
        by_cases hk : k.val = 0
        · exact ⟨⟨1,by omega⟩,fun hh => by have := congrArg Fin.val hh; simp [hk] at this⟩
        · exact ⟨⟨0,by omega⟩,fun hh => hk (congrArg Fin.val hh.symm)⟩
      exact Or.inr ⟨e ⟨i,q,a⟩,e ⟨i,q,b⟩,fun t =>
        ⟨same i q k a b t,cross i k q hq.symm a b t,cross i q k hq a b t⟩⟩
    · exact Or.inl (cross i k l hkl a b)
  · exact Or.inl (off i j h k l a b)

end Q473Plus.Lie.Nearby
