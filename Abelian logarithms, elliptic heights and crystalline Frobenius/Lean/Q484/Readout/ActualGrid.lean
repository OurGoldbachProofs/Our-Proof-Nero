import Q484.Readout.GridConjugate
import Q484.Readout.FullGridPerm
import Q484.Readout.GridPoints
import Q484.Readout.ConjugateTower
import Q484.Readout.GlobalProducts
import Q484.Readout.ConjugateRows
import Q484.Readout.TangentRow
import Q484.Geometry.Universal

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry Matrix

variable {K L Ω : Type} [Field K] [Field L] [Field Ω]
  [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
  [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
  {A : AbelianVariety K} {I V : Type} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module ℂ V] {N : ℕ} [NeZero N]

theorem actual_grid_action (E : VectorExtension A)
    (e : (I → ℂ) ≃ₗ[ℂ] V) (exp : V →+ fieldRows E.total ℂ)
    (ker : ∀ z : I → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (t : V ≃ₗ[ℂ] (I → ℂ)) (u : V) (Q : fieldRows E.total L)
    (label : (I → ZMod N) →+ fieldRows E.total L)
    (hi : Function.Injective label)
    (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
    (hf : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
    (hQ : towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total Q) = exp ((N : ℂ)⁻¹ • u))
    (hl : ∀ v, towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total (label v)) =
      periodValue (exp.comp e.toLinearMap.toAddMonoidHom) N v)
    (k : ℕ) (g : L ≃ₐ[K] L) (p : Fin k → FullGrid I N) :
    let q := orderedGridPerm label hi ho Q hf k g p
    let P := gridPointEquiv Q label hi ho
    let σ := embeddingArrow (conjugateEmbedding K L Ω g)
    (∀ r, (q r).1 = (p r).1) ∧
    (∀ r, g • (P (p r)).val.2.1 = (P (q r)).val.2.1) ∧
    (∀ r j, g • (P (p r)).val.2.2 j = (P (q r)).val.2.2 j) ∧
    globalOrdered label hi ho Q hf k g
      (fun z => ∏ r, globalRow (p r).1.val (p r).2.1 (p r).2.2 (z r)) =
      (fun z => ∏ r, globalRow (q r).1.val (q r).2.1 (q r).2.2 (z r)) ∧
    (∀ r, restrictPoints E.total σ (P (p r)).val.2.1 =
      exp (t.symm ((N : ℂ)⁻¹ • (((q r).1.val : ℂ) • t u + periodMatrix e t *ᵥ
        (fun i => (((q r).2.1 i).val : ℂ)))))) ∧
    ∀ r j, restrictPoints E.total σ ((P (p r)).val.2.2 j) =
      exp (t.symm ((N : ℂ)⁻¹ • (periodMatrix e t *ᵥ (fun i => (((q r).2.2 j i).val : ℂ))))) := by
  intro q P σ
  refine ⟨fun _ => rfl, ?_, ?_, grid_conjugate_products E e exp ker t u Q label hi ho hf
    hQ hl g k (fun r => (p r).1.val) (fun r => (p r).2)⟩
  · intro r
    change g • ((p r).1.val • Q + label (p r).2.1) =
      (p r).1.val • Q + label (torsionAction label hi ho g (p r).2.1 +
        (p r).1.val • shiftLabel label ho Q hf g)
    rw [smul_add, smul_comm g (p r).1.val, map_add, map_nsmul, label_torsionAction,
      label_shiftLabel, smul_sub]
    abel
  · intro r j
    exact (label_torsionAction label hi ho g ((p r).2.2 j)).symm

end Q484.Readout
