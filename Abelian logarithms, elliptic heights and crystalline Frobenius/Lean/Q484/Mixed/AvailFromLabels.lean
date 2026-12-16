import Q484.Mixed.ComplexDivision
import Q484.Readout.Basis

open Q484.Geometry Q484.Readout CategoryTheory
open scoped CategoryTheory.MonObj

namespace Q484.Mixed

theorem avail_from_labels {K Ω I T : Type} [Field K] [Field Ω]
    [Algebra K Ω] [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    [IsAlgClosed Ω] [CharZero Ω]
    {A : AbelianVariety K} (E : VectorExtension A) (D : IntermediateField K Ω)
    (expE : (I → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    {N : ℕ} [NeZero N] (label : (I ⊕ T → ZMod N) →+ vectorPoints E T D)
    (hl : ∀ w, vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
      (vectorTower E T D Ω (label w)) = periodValue (complexProductExp expE) N w) :
    ∀ y : vectorPoints E T Ω, N • y = 0 → ∃ x, vectorTower E T D Ω (label x) = y := by
  let k := vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
  have ki : Function.Injective k := vectorEmbedding_injective E T _ _ (complexTower_injective Ω E)
  intro y hy
  obtain ⟨x, hx⟩ := periodMap_surjective (complexProductExp (T := T) expE)
    (complexProductExp_ker expE ker) N (complexProductExp_onto expE onto)
    (k y) (by rw [← map_nsmul, hy, map_zero])
  exact ⟨x, ki ((hl x).trans hx)⟩

end Q484.Mixed
