import Q473Plus.Effect.Atlas

namespace Q473Plus.Effect.Atlas

/-- Project 04 supplies an encard bound, so neither the union of the
    rational charts nor each individual chart is assumed finite. -/
theorem finite_atlas {k : ℕ} (charts : Fin k → Chart) (m d : ℕ)
    {Y : Type*} {X : Fin k → Type*} (points : ∀ i, Set (X i))
    (encode : Y → Σ i, points i) (hinj : Function.Injective encode)
    (D : ℕ) (hD : D ≤ degreeBound m d)
    (count : ∀ i σ, D ≤ σ → (charts i).ambient ≤ σ → (charts i).degree ≤ σ →
      (points i).encard ≤ (ack 23 (σ+1) : ℕ)) :
    Finite Y ∧ Nat.card Y ≤ atlasCount charts m d := by
  classical
  have hf (i : Fin k) : (points i).Finite :=
    Set.finite_of_encard_le_coe (count i (sigma (charts i) (degreeBound m d))
      (hD.trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)))
  letI : ∀ i, Fintype (points i) := fun i => (hf i).fintype
  have hY := Finite.of_injective encode hinj
  refine ⟨hY, sum_charts charts m d (fun i => points i) encode hinj D hD ?_⟩
  intro i σ h1 h2 h3
  have he := count i σ h1 h2 h3
  rw [(hf i).encard_eq_coe_toFinset_card] at he
  have hn : (hf i).toFinset.card ≤ ack 23 (σ+1) := by exact_mod_cast he
  rw [Nat.card_eq_fintype_card]
  simpa using hn

theorem level_points {k : ℕ} (charts : Fin k → Chart) (m d : ℕ)
    {Y Γ : Type*} [Finite Γ] {X : Fin k → Type*} (points : ∀ i, Set (X i))
    (encode : Y → Σ i, points i) (hinj : Function.Injective encode)
    (e : ℕ) (he : e ≤ d)
    (ρ : Γ → Fin (2*m) → Fin (2*m) → ZMod (level m)) (hρ : Function.Injective ρ)
    (count : ∀ i σ, e * Nat.card Γ ≤ σ → (charts i).ambient ≤ σ →
      (charts i).degree ≤ σ → (points i).encard ≤ (ack 23 (σ+1) : ℕ)) :
    Finite Y ∧ Nat.card Y ≤ atlasCount charts m d :=
  finite_atlas charts m d points encode hinj _ (degree_le he ρ hρ) count

end Q473Plus.Effect.Atlas
