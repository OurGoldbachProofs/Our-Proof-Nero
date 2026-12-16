import Q484.PositiveSection.LetterGoodArchAll
import Q484.PositiveSection.LetterGoodArchSingle

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.PositiveSection
open NumberField Q484.Geometry Q484.Readout Q484.Local Q484.Division Q484.Scales
open Q484.Main Q484.Projection.ProjectiveChart

set_option maxHeartbeats 1600000 in
theorem letterGoodArchOne {K : Type} [Field K] [NumberField K]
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
      ∀ {q : ℕ}, q * (n+1) ≤ ⌊R⌋₊ ^ 40 →
      ∃ arch : InfinitePlace L → FullGrid (Fin n) N → Prop,
        (∀ l x, (Finset.univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
          ¬ arch l (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
            Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
        ∀ l x, arch l x → rowHeight C Q label x l.embedding ≤ R ^ (b*r+1) := by
  obtain ⟨r,hr⟩ := letterGoodArchAll C P c hc bost f i hi hC h he hn
  refine ⟨r, ?_⟩
  filter_upwards [hr] with b hb
  filter_upwards [hb] with j hj
  intro N R _ L _ _ _ Q label hQ hinj q hq
  obtain ⟨arch,hw,hh⟩ := hj Q label hQ hinj (k := 1) (q := q)
    (by decide) (by simpa using hq)
  exact letterGoodArchSingle (fun (l : InfinitePlace L) x => rowHeight C Q label x l.embedding)
    (R ^ (b*r+1)) arch hw hh

end Q484.PositiveSection
