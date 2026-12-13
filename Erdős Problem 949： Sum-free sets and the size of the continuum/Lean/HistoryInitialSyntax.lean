import HistorySyntaxMove
import InitialDefs

namespace E949.Syntax949
open E949.Ranked E949.Restriction
variable {n : ℕ} {A B : Set (Space n)} (side : Fin n → Option Bool)
    (x y : Space n)

def privatePart : Space n →ₗ[ℚ] Space n where
  toFun v i := if side i = none then 0 else v i
  map_add' v w := by
    funext i
    by_cases h : side i = none <;> simp [h]
  map_smul' c v := by
    funext i
    by_cases h : side i = none <;> simp [h]

theorem generated_offsets (h : Generated B) : Generated (offsets side B y) := by
  have zero : Generated ({0} : Set (Space n)) := of_finite (Set.finite_singleton _)
  have eq : offsets side B y =
      (affine (n := n) (m := n) (privatePart side,0) ⁻¹' ({0} : Set (Space n))) ∩
      (affine (n := n) (m := n) (LinearMap.id,y) ⁻¹' B) := by
    ext u
    change ((∀ i, side i ≠ none → u i = 0) ∧ y + u ∈ B) ↔
      (privatePart side u + 0 = 0 ∧ u + y ∈ B)
    rw [add_zero,add_comm u y]
    apply and_congr_left
    intro _
    constructor
    · intro hu
      funext i
      by_cases h0 : side i = none
      · simp [privatePart,h0]
      · simp [privatePart,h0,hu i h0]
    · intro hu i hi
      simpa [privatePart,hi] using congrFun hu i
  rw [eq]
  exact (zero.preimage (privatePart side,0)).inter (h.preimage (LinearMap.id,y))

theorem generated_initial (hA : Generated A) (hB : Generated B) :
    Generated (initialSpectrum A B x y side) := by
  have single : Generated ({x} : Set (Space n)) := of_finite (Set.finite_singleton _)
  have hull : Generated (dyHull (insert x (offsets side B y))) := by
    have u := single.union (generated_offsets side y hB)
    rw [Set.singleton_union] at u
    exact u.hull
  let plus : Aff n n := (LinearMap.id,y)
  let minus : Aff n n := (-LinearMap.id,-y)
  have eq : initialSpectrum A B x y side =
      (A ∪ B) ∪ ((affine plus '' dyHull (insert x (offsets side B y))) ∪
        (affine minus '' dyHull (insert x (offsets side B y)))) := by
    ext z
    constructor
    · rintro (h|⟨w,hw,rfl|rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨w,hw,show w+y = y+w from add_comm w y⟩)
      · exact Or.inr (Or.inr ⟨w,hw,show -w + -y = -(y+w) by abel⟩)
    · rintro (h|⟨w,hw,rfl⟩|⟨w,hw,rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨w,hw,Or.inl (show w+y = y+w from add_comm w y)⟩
      · exact Or.inr ⟨w,hw,Or.inr (show -w + -y = -(y+w) by abel)⟩
  rw [eq]
  exact (hA.union hB).union ((hull.image plus).union (hull.image minus))

#print axioms generated_initial
end E949.Syntax949
