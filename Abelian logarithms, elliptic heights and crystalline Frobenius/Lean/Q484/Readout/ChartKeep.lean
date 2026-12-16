import Q484.Readout.GaloisJet

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {n N : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)

def chartKeep (x : FullGrid (Fin n) N) : Prop :=
  ∀ j : Option (Fin n), (gridBlock Q label x j).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U

theorem chartKeep_fullGridPerm
    (hi : Function.Injective label)
    (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
    (hf : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
    (g : L ≃ₐ[K] L) (x : FullGrid (Fin n) N) :
    chartKeep C Q label (fullGridPerm label hi ho Q hf g x) ↔ chartKeep C Q label x := by
  have step (a : L ≃ₐ[K] L) (y : FullGrid (Fin n) N) (hy : chartKeep C Q label y) :
      chartKeep C Q label (fullGridPerm label hi ho Q hf a y) := by
    intro j
    rw [← gridBlock_smul Q label hi ho hf a y j]
    exact embedding_mem a.toRingEquiv.toRingHom C.U (gridBlock Q label y j).toMul.left (hy j)
  refine ⟨fun hx => ?_, step g x⟩
  have hback := step g⁻¹ _ hx
  rw [map_inv] at hback
  let p := fullGridPerm label hi ho Q hf g
  have heq : p⁻¹ (p x) = x := p.symm_apply_apply x
  change chartKeep C Q label (p⁻¹ (p x)) at hback
  rw [heq] at hback
  exact hback

end Q484.Readout

