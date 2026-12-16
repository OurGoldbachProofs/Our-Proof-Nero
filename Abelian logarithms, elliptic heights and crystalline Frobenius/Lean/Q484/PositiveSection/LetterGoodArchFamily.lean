import Q484.PositiveSection.LetterGoodArchPlaces
import Q484.Scales.Paper
import Q484.Geometry.Points

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.PositiveSection
open NumberField Q484.Geometry Q484.Readout Q484.Local Q484.Division Q484.Scales Filter

set_option maxHeartbeats 1500000 in
theorem letterGoodArchFamily {K : Type} [Field K] [NumberField K]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {n : ℕ} {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (P : E.points) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (e : ℕ)
    (h : ∀ σ : K →+* ℂ, letI := σ.toAlgebra;
      ∃ (B : ℝ) (r : ℕ), 1 ≤ B ∧ ∀ᶠ b : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
      let N := m j ^ e
      let R := smoothR (m j)
      ∀ [NeZero N] {L : Type} [Field L] [Algebra K L] (ψ : L →ₐ[K] ℂ)
        (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L),
        N • Q = restrictPoints E.total (fieldPointArrow K L) P → Function.Injective label →
        ∃ bad : Fin N → Finset (Fin n → ZMod N),
          (∀ t, (bad t).card * ⌊R⌋₊ ^ 40 ≤ Nat.card (Fin n → ZMod N)) ∧
          ∀ x : FullGrid (Fin n) N, x.2.1 ∉ bad x.1 → (∀ i, x.2.2 i ∉ bad 0) →
            rowHeight C Q label x ψ.toRingHom ≤ max 2 (B * ((8 * (R ^ b)⁻¹)^r)⁻¹)) :
    ∃ r : ℕ, ∀ᶠ b : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
    let N := m j ^ e
    let R := smoothR (m j)
    ∀ [NeZero N] {L : Type} [Field L] [NumberField L] [Algebra K L]
      (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L),
      N • Q = restrictPoints E.total (fieldPointArrow K L) P → Function.Injective label →
      ∀ {k q : ℕ}, 0 < k → q * (k * (n+1)) ≤ ⌊R⌋₊ ^ 40 →
      ∃ arch : InfinitePlace L → (Fin k → FullGrid (Fin n) N) → Prop,
        (∀ l x, (Finset.univ.filter fun a : Fin k × Option (Fin n) → Fin n → ZMod N =>
          ¬ arch l (x + orderedTorsionEmbed (Fin n) N k a)).card * q ≤
            Fintype.card (Fin k × Option (Fin n) → Fin n → ZMod N)) ∧
        ∀ l x, arch l x → ∀ i, rowHeight C Q label (x i) l.embedding ≤ R ^ (b*r+1) := by
  let T : (K →+* ℂ) → ℕ → ℕ → ℝ → Prop := fun σ _ j W =>
    letI := σ.toAlgebra
    let N := m j ^ e
    let R := smoothR (m j)
    ∀ [NeZero N] {L : Type} [Field L] [Algebra K L] (ψ : L →ₐ[K] ℂ)
      (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L),
      N • Q = restrictPoints E.total (fieldPointArrow K L) P → Function.Injective label →
      ∃ bad : Fin N → Finset (Fin n → ZMod N),
        (∀ t, (bad t).card * ⌊R⌋₊ ^ 40 ≤ Nat.card (Fin n → ZMod N)) ∧
        ∀ x : FullGrid (Fin n) N, x.2.1 ∉ bad x.1 → (∀ i, x.2.2 i ∉ bad 0) →
          rowHeight C Q label x ψ.toRingHom ≤ W
  have mono : ∀ σ b j x y, x ≤ y → T σ b j x → T σ b j y := by
    intro σ b j x y hxy hx
    letI := σ.toAlgebra
    dsimp only [T] at hx ⊢
    intro _ L _ _ ψ Q label hQ hi
    obtain ⟨bad,hb,hr⟩ := hx ψ Q label hQ hi
    exact ⟨bad,hb,fun z hz hz' => (hr z hz hz').trans hxy⟩
  obtain ⟨r,hr⟩ := letterGoodArchUniform (R := fun j => smoothR (m j))
    (smooth_top.comp hm) T mono h
  refine ⟨r, ?_⟩
  filter_upwards [hr] with b hb
  filter_upwards [hb] with j hj
  intro N R _ L _ _ _ Q label hQ hi k q hk hq
  refine letterGoodArchPlaces C Q label hk R (b*r+1) hq ?_
  intro σ
  letI := σ.toAlgebra
  exact fun ψ => hj σ ψ Q label hQ hi

end Q484.PositiveSection
