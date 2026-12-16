import Q484.Stopping.Fibres

namespace Q484.Stopping

/-- Reindex all the frequencies while retaining their restrictions. -/
theorem enumerate_fibres {F G : Type*} [Group F] [Group G] [Fintype F] [Fintype G]
    (χ : F → G →* ℂˣ) (m : ℕ) (hm : Fintype.card F = m * Fintype.card G)
    (hmul : ∀ a b g, χ (a * b) g = χ a g * χ b g)
    (hsep : ∀ g : G, g ≠ 1 → ∃ f : F, χ f g ≠ 1) :
    ∃ e : (Set.range χ × Fin m) ≃ F, ∀ c i, χ (e (c,i)) = c.val := by
  classical
  have h : ∀ c : Set.range χ, Nat.card {f : F // χ f = c.val} = m := by
    rintro ⟨_, f, rfl⟩
    exact fourierFibre_card χ hmul hsep hm f
  let b : ∀ c : Set.range χ, Fin m ≃ {f : F // χ f = c.val} :=
    fun c => Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
      exact (h c).symm)
  let u : Set.range χ × Fin m → F := fun p => (b p.1 p.2).val
  have hu : ∀ c i, χ (u (c,i)) = c.val := fun c i => (b c i).property
  have hj : Function.Injective u := by
    rintro ⟨c,i⟩ ⟨d,j⟩ he
    have hcd : c = d := Subtype.ext ((hu c i).symm.trans ((congrArg χ he).trans (hu d j)))
    subst d
    have hij := (b c).injective (show b c i = b c j from Subtype.ext he)
    rw [hij]
  have hs : Function.Surjective u := by
    intro f
    let c : Set.range χ := ⟨χ f, f, rfl⟩
    obtain ⟨i, hi⟩ := (b c).surjective ⟨f, rfl⟩
    exact ⟨(c,i), congrArg Subtype.val hi⟩
  exact ⟨Equiv.ofBijective u ⟨hj, hs⟩, hu⟩

end Q484.Stopping

