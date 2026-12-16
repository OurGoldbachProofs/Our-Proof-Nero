import Q484.Local.LocalizeDen
import Q484.Local.MaximalRow

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Local
open Q484.Geometry Q484.Readout Q484.Smooth

variable {K L : Type} [Field K] [Field L] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n N : ℕ}
    [NeZero N] {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)

open IsDedekindDomain

set_option maxHeartbeats 1600000 in
theorem maximalRowUnit (x : FullGrid (Fin n) N) (I : Ideal (𝓞 L))
    (v : HeightOneSpectrum (𝓞 L)) (s : 𝓞 L) (hI : maximalRow C Q label x I)
    (hx : ∀ _h : chartKeep C Q label x,
      v.valuation L (algebraMap (𝓞 L) L s * ((x.1.val : L) / N)) ≤ 1)
    (hy : ∀ (h : chartKeep C Q label x) j u,
      v.valuation L (algebraMap (𝓞 L) L s *
        sectionValue C.U (C.coord u) (gridBlock Q label x j).toMul.left (h j)) ≤ 1) :
    ∃ a : 𝓞 L, a ∉ v.asIdeal ∧ a * s ∈ I := by
  by_cases h : chartKeep C Q label x
  · let z : Unit ⊕ (Option (Fin n) × ρ) → L := Sum.elim (fun _ => (x.1.val : L) / N)
      (fun ju => sectionValue C.U (C.coord ju.2) (gridBlock Q label x ju.1).toMul.left (h ju.1))
    have hz : ∀ i, v.valuation L (algebraMap (𝓞 L) L s * z i) ≤ 1 := by
      rintro (_ | ⟨j,u⟩)
      · exact hx h
      · exact hy h j u
    obtain ⟨a,ha,b,hb⟩ := localizeDen v (fun i => algebraMap (𝓞 L) L s * z i) hz
    refine ⟨a,ha,hI _ ?_⟩
    intro h'
    refine ⟨⟨b (.inl ()), ?_⟩, fun j u => ⟨b (.inr (j,u)), ?_⟩⟩
    · rw [map_mul, mul_assoc]
      exact hb (.inl ())
    · rw [map_mul, mul_assoc]
      exact hb (.inr (j,u))
  · exact ⟨1, v.asIdeal.primeCompl.one_mem, hI _ (fun h' => (h h').elim)⟩

end Q484.Local
