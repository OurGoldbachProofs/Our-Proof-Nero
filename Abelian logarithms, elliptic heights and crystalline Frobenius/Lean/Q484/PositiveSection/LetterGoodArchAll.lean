import Q484.PositiveSection.LetterGoodArchFamily
import Q484.Readout.ArchPlaces

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.PositiveSection
open NumberField Q484.Geometry Q484.Readout Q484.Local Q484.Division Q484.Scales
open Q484.Main Q484.Projection.ProjectiveChart

set_option maxHeartbeats 1600000 in
theorem letterGoodArchAll {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ Idx : Type} [Fintype ρ] [Fintype Idx]
    {n : ℕ} {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (P : E.points) (c : E.parameters (Fin n)) (hc : E.goodParameters c)
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; bostPeriods E) (f : A.variety.left ⟶ space Idx K) (i : Idx)
    (hi : f ⁻¹ᵁ U K i ≠ ⊥) (hC : (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U)
    {m D : ℕ → ℕ} (h : PaperScale m D) {e : ℕ} (he : 0 < e) (hn : 0 < n) :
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
  refine letterGoodArchFamily (n := n) C P h.m_top e ?_
  intro σ
  letI := σ.toAlgebra
  exact archPlaces C P c hc (bost σ) f i hi hC h he hn

end Q484.PositiveSection
