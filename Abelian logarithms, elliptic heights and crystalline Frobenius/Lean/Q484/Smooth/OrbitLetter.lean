import Q484.Smooth.GridStream

namespace Q484.Smooth

theorem orbitLetter {G Ξ T I K : Type*} [Field K] [Fintype I]
    {k m : ℕ} (good : G → Prop) (τ : G → K →+* ℂ) (Z : Ξ → Matrix I I K)
    (U : G → Ξ → Matrix I I ℂ) (cost : G → Ξ → ℕ)
    (digits : T → ℤ → List Ξ)
    (encode : T → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (hd : ∀ t u, ∀ a ∈ digits t u, ∃ l, boundedLetter m l ∧ encode t l = a)
    {B α b : ℝ} (hb : b + α ≤ B) (ha : 0 ≤ α)
    (h : ∀ g, good g → ∀ t l, boundedLetter m l →
      let a := encode t l
      ∃ L E : Matrix I I ℂ, (Z a).map (τ g) = U g a + L + E ∧
        L.rank ≤ cost g a ∧ (∀ i j, ‖U g a i j‖ ≤ b) ∧ ∀ i j, ‖E i j‖ ≤ α) :
    ∃ L E : G → Ξ → Matrix I I ℂ, ∀ g, good g → ∀ t u, ∀ a ∈ digits t u,
      (Z a).map (τ g) = U g a + L g a + E g a ∧
      (∀ i j, ‖U g a i j‖ ≤ B ∧ ‖U g a i j + E g a i j‖ ≤ B ∧ ‖E g a i j‖ ≤ α) ∧
      (L g a).rank ≤ cost g a := by
  classical
  have step (g : G) (a : Ξ) : ∃ L E : Matrix I I ℂ,
      good g → (∃ t u, a ∈ digits t u) →
      (Z a).map (τ g) = U g a + L + E ∧
      (∀ i j, ‖U g a i j‖ ≤ B ∧ ‖U g a i j + E i j‖ ≤ B ∧ ‖E i j‖ ≤ α) ∧
      L.rank ≤ cost g a := by
    by_cases hg : good g ∧ ∃ t u, a ∈ digits t u
    · obtain ⟨hg,t,u,hu⟩ := hg
      obtain ⟨l,hl,rfl⟩ := hd t u a hu
      obtain ⟨L,E,he,hr,hb',he'⟩ := h g hg t l hl
      refine ⟨L,E,fun _ _ => ⟨he,fun i j => ?_,hr⟩⟩
      exact ⟨(hb' i j).trans ((le_add_of_nonneg_right ha).trans hb),
        (norm_add_le _ _).trans ((add_le_add (hb' i j) (he' i j)).trans hb),he' i j⟩
    · exact ⟨0,0,fun h₁ h₂ => (hg ⟨h₁,h₂⟩).elim⟩
  choose L E hLE using step
  exact ⟨L,E,fun g hg t u a ha' => hLE g a hg ⟨t,u,ha'⟩⟩

end Q484.Smooth
