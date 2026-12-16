import Q484.Mixed.BoundedSequence
import Q484.Mixed.ComplexDivision

open Q484.Geometry Q484.Readout Q484.Division CategoryTheory NumberField Filter
open scoped CategoryTheory.MonObj

namespace Q484.Quant
open Q484.Mixed

set_option maxHeartbeats 1600000 in
theorem mixed_label_sequence {K T I : Type} [Field K] [NumberField K] [Fintype T] [Fintype I]
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosed Ω] [IsGalois K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (R : E.points × Additive (T → Kˣ)) (milne : A.MilneFiniteFlat)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (hgood : milneMarkedField (A := A) Ω (E.project _ R.1) S)
    (hFW : ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (T : Finset ℕ),
      fwDifferentBound K L T)
    (expE : (I → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (N : ℕ → ℕ) (hN : ∀ᶠ r in atTop, 0 < N r) :
    let d := Fintype.card I ^ 2 + Fintype.card I + 1 + Fintype.card T
    ∃ B : Finset ℕ, (∀ q ∈ B, Nat.Prime q) ∧
    ∃ F : ℕ → IntermediateField K Ω, ∃ _nf : ∀ r, NumberField (F r),
      (∀ r, FiniteDimensional K (F r)) ∧ (∀ r, Normal K (F r)) ∧
      ∃ Q : ∀ r, vectorPoints E T (F r), ∀ᶠ r in atTop,
        Module.finrank K (F r) ≤ N r ^ d ∧ unramifiedOutside K (F r) (B ∪ (N r).primeFactors) ∧
        (Module.finrank ℚ (F r) : ℝ) + Q484.Division.rootDiscr (F r) ≤
          divisionBoundConstant K B * (N r : ℝ) ^ (d + 1) ∧
        N r • Q r = vectorMarked E T R ∧
        0 < N r ∧ ∀ [NeZero (N r)],
          ∃ label : (I ⊕ T → ZMod (N r)) →+ vectorPoints E T (F r),
            Function.Injective label ∧
            (∀ y, N r • y = 0 → ∃ x, label x = y) ∧
            (∀ v, vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
              (vectorTower E T (F r) Ω (label v)) = periodValue (complexProductExp expE) (N r) v) := by
  intro d
  obtain ⟨B,hb,F,nf,hf,hn,Q,hq⟩ :=
    bounded_sequence Ω E R milne S hS hgood hFW expE onto ker N hN
  refine ⟨B,hb,F,nf,hf,hn,Q,?_⟩
  filter_upwards [hN,hq] with r hr h
  obtain ⟨hd,hu,hdisc,eq,he,hμ⟩ := h
  refine ⟨hd,hu,hdisc,eq,hr,?_⟩
  intro _
  have hinj := vectorTower_injective E T (F r) Ω
  obtain ⟨label,hl,hs,hi,_⟩ := periodLabels_uniform (N r)
    (vectorTower E T (F r) Ω) hinj (vectorTower_cover E T (F r) Ω he hμ)
    (vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ))
    (vectorEmbedding_injective E T _ _ (complexTower_injective Ω E))
    (vectorEmbedding_algebraic E T _ _ (complex_torsion_of_milne Ω E milne (N r) hr))
    (LinearEquiv.refl ℂ (I ⊕ T → ℂ)) (complexProductExp expE)
    (complexProductExp_onto expE onto) (complexProductExp_ker expE ker)
  refine ⟨label,hi,?_,hl⟩
  intro y hy
  obtain ⟨x,hx⟩ := hs (vectorTower E T (F r) Ω y) (by rw [← map_nsmul,hy,map_zero])
  exact ⟨x,hinj hx⟩

end Q484.Quant
