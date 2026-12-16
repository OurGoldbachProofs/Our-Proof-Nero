import Mathlib

namespace Q484.Upper

theorem cleanShift {Ξ X Y Z W : Type} [Fintype X]
    (letter : Ξ → Y ⊕ Z) (adm : Ξ → Prop) (ok : Y → W → Prop)
    (M : Ξ → Matrix X X ℂ) (T : Y → W → Matrix X X ℂ) (k : ℕ) (tol : ℝ) (ht : 0 ≤ tol)
    (left : ∀ l, adm l → ∀ f, letter l = Sum.inl f →
      ∃ o, ok f o ∧ ∃ L E : Matrix X X ℂ, M l - T f o = L + E ∧
        k * L.rank ≤ Fintype.card X ∧ ∀ i j, ‖E i j‖ ≤ tol) :
    ∃ Z' : Ξ → Matrix X X ℂ, (∀ l i j, ‖(M l - Z' l) i j‖ ≤ tol) ∧
      (∀ l, adm l → ∀ f, letter l = Sum.inl f →
        ∃ o, ok f o ∧ k * (Z' l - T f o).rank ≤ Fintype.card X) ∧
      (∀ l z, letter l = Sum.inr z → Z' l = M l) := by
  classical
  have aux (l : Ξ) : ∃ P : Matrix X X ℂ, (∀ i j, ‖(M l - P) i j‖ ≤ tol) ∧
      (adm l → ∀ f, letter l = Sum.inl f →
        ∃ o, ok f o ∧ k * (P - T f o).rank ≤ Fintype.card X) ∧
      (∀ z, letter l = Sum.inr z → P = M l) := by
    by_cases h : adm l
    · cases he : letter l with
      | inl f =>
        obtain ⟨o,ho,L,E,heq,hr,hE⟩ := left l h f he
        refine ⟨M l - E,by simpa using hE,?_,by simp⟩
        intro _ f' hf
        cases hf
        refine ⟨o,ho,?_⟩
        rw [show M l - E - T f o = L by rw [sub_right_comm,heq]; abel]
        exact hr
      | inr z => exact ⟨M l,by intro i j; simpa using ht,by simp,by simp⟩
    · exact ⟨M l,by intro i j; simpa using ht,by simp [h],by simp⟩
  choose P hp hl hr using aux
  exact ⟨P,hp,hl,hr⟩

end Q484.Upper

