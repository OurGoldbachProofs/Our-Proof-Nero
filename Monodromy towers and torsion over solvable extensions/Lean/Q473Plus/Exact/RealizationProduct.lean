import Q473Plus.Exact.RealizationSymplectic

namespace Q473Plus.Exact.Words

variable {I G : Type*} [Group G] {F : I → Type*} [∀ i, Group (F i)]

/-- The restriction to a subgroup at one place does not shrink the image
at any different place. -/
theorem full_away_projection (ρ : G →* ∀ i, F i) (sur : Function.Surjective ρ)
    (p l : I) (hne : p ≠ l) (U : Subgroup (F p)) (b : F l) :
    ∃ g : U.comap ((Pi.evalMonoidHom F p).comp ρ), ρ g.val l = b := by
  classical
  let z : ∀ i, F i := Function.update (1 : ∀ i, F i) l b
  obtain ⟨g,hg⟩ := sur z
  have h : ρ g p ∈ U := by rw [hg]; simp [z,hne]
  exact ⟨⟨g,h⟩,by change ρ g l = b; rw [hg]; simp [z]⟩

theorem restricted_away_fixed_zero {n ℓ m : ℕ} [Fact ℓ.Prime]
    (ρ : G →* ∀ i, F i) (sur : Function.Surjective ρ)
    (p l : I) (hne : p ≠ l) (U : Subgroup (F p)) (hn : 3 ≤ n)
    [MulAction G ((Fin n → ZMod (ℓ^m)) × (Fin n → ZMod (ℓ^m)))]
    (full : ∀ e : ((Fin n → ℤ_[ℓ]) × (Fin n → ℤ_[ℓ])) ≃ₗ[ℤ_[ℓ]]
        ((Fin n → ℤ_[ℓ]) × (Fin n → ℤ_[ℓ])),
      (∀ x y, splitPair (e x) (e y) = splitPair x y) →
      ∃ b : F l, ∀ g : G, ρ g l = b → ∀ x, g • reducePair (PadicInt.toZModPow m) x =
        reducePair (PadicInt.toZModPow m) (e x))
    (h : ℕ) (x : (Fin n → ZMod (ℓ^m)) × (Fin n → ZMod (ℓ^m)))
    (fixed : ∀ g ∈ Subgroup.derivedSeries (U.comap ((Pi.evalMonoidHom F p).comp ρ)) h,
       g • x = x) : x = 0 := by
  apply away_level_fixed_zero m hn _ h x fixed
  intro e he
  obtain ⟨b,hb⟩ := full e he
  obtain ⟨g,hg⟩ := full_away_projection ρ sur p l hne U b
  exact ⟨g,hb g.val hg⟩

end Q473Plus.Exact.Words
