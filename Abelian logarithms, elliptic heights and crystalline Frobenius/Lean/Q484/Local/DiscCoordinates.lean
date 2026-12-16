import Q484.Local.WeightedLetterIdentity

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
open Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase Q484.Smooth

theorem letterCoordinates_gauss {K F L : Type} [Field K] [Field F] [Algebra K F]
    [NormedField L] {A : AbelianVariety K} {E : VectorExtension A}
    {ρ : Type} [Fintype ρ] {n N d : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ) (Q : fieldRows E.total F)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (i : Fin d) (e : Option (Fin n) → Fin n ↪ Fin d)
    (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (x : FullGrid (Fin n) N) (σ : F →+* L) {δ H : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hH : 1 ≤ H)
    (hx : ‖σ ((x.1.val : F) / N)‖ ≤ 1)
    (hb : ∀ (h : chartKeep C Q label x) (j : Option (Fin n)) (t : ρ) (m : Fin n → ℕ),
      ‖σ (sectionJet C D (gridBlock Q label x j) (h j) (C.coord t) m)‖ *
        δ ^ (∑ a, m a) ≤ H) :
    ∀ u k, ‖σ (letterCoordinates C Q label i e D x u k)‖ * δ ^ (∑ a, k a) ≤ H := by
  intro u k
  have h0 : 0 ≤ H := zero_le_one.trans hH
  by_cases h : chartKeep C Q label x
  · rw [letterCoordinates, dif_pos h]
    cases u with
    | inl t =>
      simp only [Sum.elim_inl, affineJet]
      refine (mul_le_one₀ ?_ (pow_nonneg hδ _) (pow_le_one₀ hδ hδ')).trans hH
      split
      · exact hx
      · split <;> simp
    | inr j =>
      simp only [Sum.elim_inr]
      by_cases hk : k ∈ Set.range (inflateIndex (e j.1))
      · obtain ⟨m,rfl⟩ := hk
        rw [inflateIndex_sum, inflateJet, (inflateIndex_injective (e j.1)).extend_apply]
        exact hb h j.1 j.2 m
      · rw [inflateJet, Function.extend_apply' _ _ _ hk]
        simpa using h0
  · rw [letterCoordinates, dif_neg h]
    simpa using h0

end Q484.Local
