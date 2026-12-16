import Q484.PositiveSection.LetterGoodFiniteDen
import Q484.Local.MaximalRow

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.PositiveSection
open Q484.Local Q484.Geometry Q484.Readout Q484.Smooth NumberField

theorem letterGoodFiniteRow {K F : Type} [Field K] [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {n N : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ) (Q : fieldRows E.total F)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (v : FinitePlace F) (x : FullGrid (Fin n) N) (I : Ideal (𝓞 F))
    (hI : maximalRow C Q label x I) {B : ℝ} (hB : 1 ≤ B)
    (ht : chartKeep C Q label x → v ((x.1.val : F) / N) ≤ B)
    (hz : ∀ (h : chartKeep C Q label x) j u,
      v (sectionValue C.U (C.coord u) (gridBlock Q label x j).toMul.left (h j)) ≤ B) :
    ∃ r ∈ I, 1 ≤ B * v (algebraMap (𝓞 F) F r) := by
  by_cases hx : chartKeep C Q label x
  · let z : Unit ⊕ (Option (Fin n) × ρ) → F := Sum.elim (fun _ => (x.1.val : F) / N)
      (fun ju => sectionValue C.U (C.coord ju.2) (gridBlock Q label x ju.1).toMul.left
        (hx ju.1))
    have h : ∀ i, v (z i) ≤ B := by
      rintro (_ | ⟨j,u⟩)
      · exact ht hx
      · exact hz hx j u
    obtain ⟨r,hr,he⟩ := letterGoodFiniteDen v z B hB h
    exact ⟨r, hI r (fun _ => ⟨he (.inl ()), fun j u => he (.inr (j,u))⟩), hr⟩
  · exact ⟨1, hI 1 (fun h => (hx h).elim), by simpa using hB⟩

end Q484.PositiveSection
