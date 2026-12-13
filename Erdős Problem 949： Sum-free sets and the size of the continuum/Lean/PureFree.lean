import Copy
namespace E949.Ranked
variable {ι : Type} (side : ι → Option Bool) {A B : Set (ι → ℚ)}

theorem transfer_left
    (rb : ∀ b ∈ B, ∀ i, side i = some false → b i = 0)
    (agree : ∀ u : ι → ℚ, (∀ i, side i ≠ none → u i = 0) → (u ∈ A ↔ u ∈ B))
    {u : ι → ℚ} (mem : u ∈ A ∪ B) (h : ∀ i, side i = some true → u i = 0) : u ∈ A := by
  rcases mem with ha | hb
  · exact ha
  refine (agree u ?_).mpr hb
  intro i hi
  cases e : side i with
  | none => exact (hi e).elim
  | some b =>
    cases b with
    | false => exact rb u hb i e
    | true => exact h i e

theorem transfer_right
    (la : ∀ a ∈ A, ∀ i, side i = some true → a i = 0)
    (agree : ∀ u : ι → ℚ, (∀ i, side i ≠ none → u i = 0) → (u ∈ A ↔ u ∈ B))
    {u : ι → ℚ} (mem : u ∈ A ∪ B) (h : ∀ i, side i = some false → u i = 0) : u ∈ B := by
  rcases mem with ha | hb
  · refine (agree u ?_).mp ha
    intro i hi
    cases e : side i with
    | none => exact (hi e).elim
    | some b =>
      cases b with
      | false => exact h i e
      | true => exact la u ha i e
  · exact hb

theorem pure_free
    (la : ∀ a ∈ A, ∀ i, side i = some true → a i = 0)
    (rb : ∀ b ∈ B, ∀ i, side i = some false → b i = 0)
    (agree : ∀ u : ι → ℚ, (∀ i, side i ≠ none → u i = 0) → (u ∈ A ↔ u ∈ B))
    (fa : Free A) (fb : Free B) : Free (A ∪ B) := by
  have mixed : ∀ a ∈ A, ∀ b ∈ B, a+b ∉ A ∪ B := by
    rintro a ha b hb (h|h)
    · refine fa a ha b ?_ h
      refine transfer_left side rb agree (Or.inr hb) ?_
      intro i hi
      have e := la _ h i hi
      rwa [Pi.add_apply,la _ ha i hi,zero_add] at e
    · refine fb a ?_ b hb h
      refine transfer_right side la agree (Or.inl ha) ?_
      intro i hi
      have e := rb _ h i hi
      rwa [Pi.add_apply,rb _ hb i hi,add_zero] at e
  rintro a (ha|ha) b (hb|hb) h
  · apply fa a ha b hb
    refine transfer_left side rb agree h ?_
    intro i hi
    rw [Pi.add_apply,la a ha i hi,la b hb i hi,add_zero]
  · exact mixed a ha b hb h
  · exact mixed b hb a ha (by rwa [add_comm])
  · apply fb a ha b hb
    refine transfer_right side la agree h ?_
    intro i hi
    rw [Pi.add_apply,rb a ha i hi,rb b hb i hi,add_zero]

#print axioms pure_free
end E949.Ranked

