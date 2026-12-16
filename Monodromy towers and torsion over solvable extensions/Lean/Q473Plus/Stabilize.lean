import Q473Plus.TotalLog

namespace Q473Plus
open Filter Q473.Main Q473.Fields Q473.Variety
variable {X : Type*} [AddCommGroup X]

theorem stable_of_bounded (F : ℕ → AddSubgroup X) (mono : Monotone F)
    [∀ n, Finite (F n)] (bound : ∃ b : ℕ, ∀ n, Nat.card (F n) ≤ b) :
    ∃ n, ∀ k ≥ n, F k = F n := by
  classical
  obtain ⟨b,hb⟩ := bound
  let c (n : ℕ) := Nat.card (F n)
  have fin : (Set.range c).Finite :=
    (Set.finite_Iic b).subset (by rintro _ ⟨n,rfl⟩; exact hb n)
  obtain ⟨_,⟨n,rfl⟩,maximal⟩ := Set.Finite.exists_maximalFor id (Set.range c) fin (Set.range_nonempty c)
  refine ⟨n,fun k hk => le_antisymm ?_ (mono hk)⟩
  let f : F n → F k := Set.inclusion (show (F n : Set X) ⊆ F k from mono hk)
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun z : F k => z.val) h)
  have le : c k ≤ c n := maximal (Set.mem_range_self k) (Nat.card_le_card_of_injective f inj)
  have surj : Function.Surjective f := by
    let e : F k ≃ F n := (Finite.equivFinOfCardEq (α := ↥(F k)) (le_antisymm le (Nat.card_le_card_of_injective f inj))).trans (Finite.equivFin (↥(F n))).symm
    have hs := Finite.surjective_of_injective (e.injective.comp inj)
    intro y
    obtain ⟨x,hx⟩ := hs (e y)
    exact ⟨x,e.injective hx⟩
  intro x hx
  obtain ⟨y,hy⟩ := surj ⟨x,hx⟩
  have eq : y.val = x := congrArg (fun z : F k => z.val) hy
  exact eq ▸ y.property

theorem stabilizes_iff_finite (F : ℕ → AddSubgroup X) (mono : Monotone F)
    [∀ n, Finite (F n)] (cover : ∀ x, ∃ n, x ∈ F n) :
    (∃ n, ∀ k ≥ n, F k = F n) ↔ Finite X := by
  constructor
  · rintro ⟨n,hn⟩
    apply Finite.of_surjective (F n).subtype
    intro x
    obtain ⟨k,hk⟩ := cover x
    have he : x ∈ F (max k n) := mono (le_max_left _ _) hk
    rw [hn _ (le_max_right _ _)] at he
    exact ⟨⟨x,he⟩,rfl⟩
  · intro h
    exact stable_of_bounded F mono ⟨Nat.card X,fun n =>
      Nat.card_le_card_of_injective (F n).subtype Subtype.val_injective⟩

end Q473Plus



