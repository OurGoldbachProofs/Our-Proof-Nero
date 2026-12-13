import RankTrigger

namespace E949.Ranked
variable {ι α : Type} [Fintype ι] [LinearOrder α] [OrderBot α]

theorem pure_mid (ht : ι → α) (pairRank : ι → ι → α) (side : ι → Option Bool)
    {A B : Set (ι → ℚ)}
    (la : ∀ a ∈ A, ∀ i, side i = some true → a i = 0)
    (rb : ∀ b ∈ B, ∀ i, side i = some false → b i = 0)
    (agree : ∀ u : ι → ℚ, (∀ i, side i ≠ none → u i = 0) → (u ∈ A ↔ u ∈ B))
    (cross : ∀ i, side i = some false → ∀ k, side k = some true →
      ∀ j, side j = none → ht j ≤ pairRank i k)
    (am : MidRule ht pairRank A) (bm : MidRule ht pairRank B) :
    MidRule ht pairRank (A ∪ B) := by
  have mixed : ∀ x ∈ A, ∀ y ∈ B, trigger ht pairRank x y → mid x y ∈ A ∪ B := by
    intro x hx y hy hd
    by_cases h : ∀ i, side i ≠ none → x i = 0
    · exact Or.inr (bm x ((agree x h).mp hx) y hy hd)
    by_cases g : ∀ i, side i ≠ none → y i = 0
    · exact Or.inl (am x hx y ((agree y g).mpr hy) hd)
    push Not at h g
    obtain ⟨i,hi,xi⟩ := h
    obtain ⟨k,hk,yk⟩ := g
    have si : side i = some false := by
      have ne : side i ≠ some true := fun he => xi (la x hx i he)
      cases e : side i with
      | none => exact (hi e).elim
      | some b => cases b with
        | false => rfl
        | true => exact (ne e).elim
    have sk : side k = some true := by
      have ne : side k ≠ some false := fun he => yk (rb y hy k he)
      cases e : side k with
      | none => exact (hk e).elim
      | some b => cases b with
        | false => exact (ne e).elim
        | true => rfl
    exfalso
    refine no_cross ht pairRank x y (i := i) (k := k) ?_ ?_ ?_ ?_ hd
    · intro e
      subst k
      rw [si] at sk
      contradiction
    · rw [rb y hy i si]
      exact xi
    · rw [la x hx k sk]
      exact yk.symm
    · intro j hj he
      apply cross i si k sk j
      cases e : side j with
      | none => rfl
      | some b => cases b with
        | false => exact (hj (he.symm.trans (rb y hy j e))).elim
        | true => exact (hj (la x hx j e)).elim
  rintro x (hx|hx) y (hy|hy) hd
  · exact Or.inl (am x hx y hy hd)
  · exact mixed x hx y hy hd
  · rw [show mid x y = mid y x by funext i; simp only [mid,add_comm]]
    exact mixed y hy x hx (trigger_flip ht pairRank x y hd)
  · exact Or.inr (bm x hx y hy hd)

#print axioms pure_mid
end E949.Ranked
