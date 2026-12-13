import InitialDefs
import PureFree

namespace E949.Ranked
variable {ι : Type} (side : ι → Option Bool)
    {A B : Set (ι → ℚ)} {x y : ι → ℚ} {ξ η : ι}

theorem initial_left
    (rb : ∀ b ∈ B, ∀ i, side i = some false → b i = 0)
    (agree : ∀ u : ι → ℚ, (∀ i, side i ≠ none → u i = 0) → (u ∈ A ↔ u ∈ B))
    (lx : ∀ i, side i = some true → x i = 0)
    (hη : side η = some true) (hy : y η ≠ 0)
    {u : ι → ℚ} (left : ∀ i, side i = some true → u i = 0) :
    u ∈ initialSpectrum A B x y side ↔ u ∈ A := by
  have level : ∀ w ∈ dyHull (insert x (offsets side B y)), (y+w) η = y η := by
    intro w hw
    have hw0 := dyHull_vanish (D := offsets side B y) (lx η hη)
      (fun _ hv => hv.1 η (by simp [hη])) hw
    rw [Pi.add_apply,hw0,add_zero]
  constructor
  · rintro (h|⟨w,hw,rfl|rfl⟩)
    · exact transfer_left side rb agree h left
    · exact (hy ((level w hw).symm.trans (left η hη))).elim
    · have h := left η hη
      rw [Pi.neg_apply,level w hw,neg_eq_zero] at h
      exact (hy h).elim
  · exact fun h => Or.inl (Or.inl h)

theorem initial_right
    (la : ∀ a ∈ A, ∀ i, side i = some true → a i = 0)
    (agree : ∀ u : ι → ℚ, (∀ i, side i ≠ none → u i = 0) → (u ∈ A ↔ u ∈ B))
    (symB : ∀ v ∈ B, -v ∈ B)
    (ry : ∀ i, side i = some false → y i = 0)
    (hξ : side ξ = some false) (hx : x ξ ≠ 0)
    (closed : ∀ u ∈ offsets side B y, ∀ v ∈ offsets side B y, mid u v ∈ offsets side B y)
    {u : ι → ℚ} (right : ∀ i, side i = some false → u i = 0) :
    u ∈ initialSpectrum A B x y side ↔ u ∈ B := by
  have zero : ∀ w ∈ dyHull (insert x (offsets side B y)), (y+w) ξ = 0 → y+w ∈ B := by
    intro w hw he
    rw [Pi.add_apply,ry ξ hξ,zero_add] at he
    have root : ∀ v ∈ offsets side B y, v ξ = 0 := fun _ hv => hv.1 ξ (by simp [hξ])
    exact (dyHull_zero hx root closed hw he).2
  constructor
  · rintro (h|⟨w,hw,rfl|rfl⟩)
    · exact transfer_right side la agree h right
    · exact zero w hw (right ξ hξ)
    · have h := right ξ hξ
      rw [Pi.neg_apply,neg_eq_zero] at h
      exact symB _ (zero w hw h)
  · exact fun h => Or.inl (Or.inr h)

#print axioms initial_left
#print axioms initial_right
end E949.Ranked
