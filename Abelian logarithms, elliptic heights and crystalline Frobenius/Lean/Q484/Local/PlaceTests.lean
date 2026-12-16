import Mathlib

namespace Q484.Local
noncomputable section
open Finset

variable {L R C D J X I : Type*} [Fintype C] [Fintype D]

def placeTests (S : Finset L) (T : Finset R) : Finset (L ⊕ R) :=
  S.disjSum T

@[simp] theorem placeTests_card (S : Finset L) (T : Finset R) :
    (placeTests S T).card = S.card + T.card := by
  simp [placeTests]

def placeSmallSets (F : L → J → C → Finset X) (G : R → J → D → Finset X) :
    L ⊕ R → J → Fin (max (Fintype.card C) (Fintype.card D)) → Finset X
  | .inl t, j, h =>
    if e : h.val < Fintype.card C then F t j ((Fintype.equivFin C).symm ⟨h.val, e⟩) else ∅
  | .inr t, j, h =>
    if e : h.val < Fintype.card D then G t j ((Fintype.equivFin D).symm ⟨h.val, e⟩) else ∅

theorem placeSmallSets_count {S : Finset L} {T : Finset R}
    (F : L → J → C → Finset X) (G : R → J → D → Finset X) {b : ℕ}
    (hF : ∀ t ∈ S, ∀ j h, (F t j h).card ≤ b)
    (hG : ∀ t ∈ T, ∀ j h, (G t j h).card ≤ b) :
    ∀ t ∈ placeTests S T, ∀ j h, (placeSmallSets F G t j h).card ≤ b := by
  rintro (t | t) ht j h
  · simp only [placeTests, inl_mem_disjSum] at ht
    simp only [placeSmallSets]
    split
    · exact hF t ht j _
    · simp
  · simp only [placeTests, inr_mem_disjSum] at ht
    simp only [placeSmallSets]
    split
    · exact hG t ht j _
    · simp

variable (S : Finset L) (T : Finset R) (F : L → J → C → Finset X) (G : R → J → D → Finset X)
    {a : I → J → X} {P : I → Prop}

theorem placeTests_left
    (h : ∃ t ∈ S, ∀ i, P i → ∃ j k, a i j ∈ F t j k) :
    ∃ t ∈ placeTests S T, ∀ i, P i → ∃ j k, a i j ∈ placeSmallSets F G t j k := by
  obtain ⟨t, ht, H⟩ := h
  refine ⟨.inl t, by simpa [placeTests] using ht, ?_⟩
  intro i hi
  obtain ⟨j, k, hk⟩ := H i hi
  let n := Fintype.equivFin C k
  refine ⟨j, ⟨n.val, lt_of_lt_of_le n.isLt (le_max_left _ _)⟩, ?_⟩
  simpa [placeSmallSets, n.isLt, n] using hk

theorem placeTests_right
    (h : ∃ t ∈ T, ∀ i, P i → ∃ j k, a i j ∈ G t j k) :
    ∃ t ∈ placeTests S T, ∀ i, P i → ∃ j k, a i j ∈ placeSmallSets F G t j k := by
  obtain ⟨t, ht, H⟩ := h
  refine ⟨.inr t, by simpa [placeTests] using ht, ?_⟩
  intro i hi
  obtain ⟨j, k, hk⟩ := H i hi
  let n := Fintype.equivFin D k
  refine ⟨j, ⟨n.val, lt_of_lt_of_le n.isLt (le_max_right _ _)⟩, ?_⟩
  simpa [placeSmallSets, n.isLt, n] using hk

end
end Q484.Local
