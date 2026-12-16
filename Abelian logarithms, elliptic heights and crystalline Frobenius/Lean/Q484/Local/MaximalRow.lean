import Q484.Local.MaximalDen
import Q484.Readout.GridRowHeight

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Local
open Q484.Geometry Q484.Readout Q484.Smooth

variable {K L : Type} [Field K] [Field L] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n N : ℕ}
    [NeZero N] {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)

def maximalRow (x : FullGrid (Fin n) N) (I : Ideal (𝓞 L)) : Prop :=
  ∀ a : 𝓞 L, (∀ hx : chartKeep C Q label x,
    (∃ b : 𝓞 L, algebraMap (𝓞 L) L a * ((x.1.val : L) / N) = algebraMap (𝓞 L) L b) ∧
    ∀ j u, ∃ b : 𝓞 L, algebraMap (𝓞 L) L a *
      sectionValue C.U (C.coord u) (gridBlock Q label x j).toMul.left (hx j) =
        algebraMap (𝓞 L) L b) → a ∈ I

theorem maximizeRow (x : FullGrid (Fin n) N) (D : Ideal (𝓞 L))
    (hd : D ≠ ⊥) (hx : chartKeep C Q label x → IdealClears D ((x.1.val : L) / N))
    (hy : ∀ (h : chartKeep C Q label x) j u, IdealClears D
      (sectionValue C.U (C.coord u) (gridBlock Q label x j).toMul.left (h j))) :
    ∃ I : Ideal (𝓞 L), I ≠ ⊥ ∧ normalizedLogNorm I ≤ normalizedLogNorm D ∧
      maximalRow C Q label x I ∧
      (chartKeep C Q label x → IdealClears I ((x.1.val : L) / N)) ∧
      ∀ (h : chartKeep C Q label x) j u, IdealClears I
        (sectionValue C.U (C.coord u) (gridBlock Q label x j).toMul.left (h j)) := by
  by_cases h : chartKeep C Q label x
  · let z : Unit ⊕ (Option (Fin n) × ρ) → L := Sum.elim (fun _ => (x.1.val : L) / N)
      (fun ju => sectionValue C.U (C.coord ju.2) (gridBlock Q label x ju.1).toMul.left (h ju.1))
    have clear : ∀ j, IdealClears D (z j) := by
      rintro (i | ⟨j,u⟩)
      · exact hx h
      · exact hy h j u
    refine ⟨maximalDen z, maximalDen_ne_bot hd clear, maximalDen_logNorm_le hd clear, ?_,
      fun _ => maximalDen_clears z (.inl ()), fun _ j u => maximalDen_clears z (.inr (j,u))⟩
    intro a ha
    change ∀ j, ∃ b : 𝓞 L, algebraMap (𝓞 L) L a * z j = algebraMap (𝓞 L) L b
    rintro (i | ⟨j,u⟩)
    · exact (ha h).1
    · exact (ha h).2 j u
  · exact ⟨⊤, top_ne_bot, normalizedLogNorm_antitone hd le_top,
      fun _ _ => trivial, fun h' => (h h').elim, fun h' => (h h').elim⟩

end Q484.Local
