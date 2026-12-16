import Q484.PositiveSection.LetterGoodArchPowerFamily
import Q484.Readout.ArchPower

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.PositiveSection
open NumberField Q484.Geometry Q484.Readout Q484.Local Q484.Division
open Q484.Main Q484.Projection.ProjectiveChart

set_option maxHeartbeats 1600000 in
theorem letterGoodArchPower {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ Idx : Type} [Fintype ρ] [Fintype Idx]
    {n : ℕ} {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (P : E.points) (c : E.parameters (Fin n)) (hc : E.goodParameters c)
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; bostPeriods E) (f : A.variety.left ⟶ space Idx K) (i : Idx)
    (hi : f ⁻¹ᵁ U K i ≠ ⊥) (hC : (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U)
    (hn : 0 < n) :
    ∃ (ε : ℝ) (v : ℕ), 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
    ∀ [NeZero N] {L : Type} [Field L] [NumberField L] [Algebra K L]
      (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L),
      N • Q = restrictPoints E.total (fieldPointArrow K L) P → Function.Injective label →
      ∀ {q : ℕ}, q * (n+1) ≤ ⌊(N : ℝ)^ε⌋₊ →
      ∃ arch : InfinitePlace L → FullGrid (Fin n) N → Prop,
        (∀ l x, (Finset.univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
          ¬ arch l (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
            Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
        ∀ l x, arch l x → rowHeight C Q label x l.embedding ≤ (N : ℝ)^v := by
  refine letterGoodArchPowerFamily (n := n) C P ?_
  intro σ
  letI := σ.toAlgebra
  exact archPower C P c hc (bost σ) f i hi hC hn

end Q484.PositiveSection

