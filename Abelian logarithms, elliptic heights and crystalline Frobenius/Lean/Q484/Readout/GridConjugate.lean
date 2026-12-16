import Q484.Readout.GridPerm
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

theorem grid_conjugate_products (E : VectorExtension A)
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
    (g : L ≃ₐ[K] L) (k : ℕ) (x : Fin k → ℕ)
    (p : Fin k → GridBlock I N) :
    let q := fun r => gridPerm label hi ho Q hf (x r) g (p r)
    globalOrdered label hi ho Q hf k g
      (fun z => ∏ r, globalRow (x r) (p r).1 (p r).2 (z r)) =
      (fun z => ∏ r, globalRow (x r) (q r).1 (q r).2 (z r)) ∧
    (∀ r, restrictPoints E.total (embeddingArrow (conjugateEmbedding K L Ω g))
      (x r • Q + label (p r).1) =
      exp (t.symm ((N : ℂ)⁻¹ • ((x r : ℂ) • t u + periodMatrix e t *ᵥ
        (fun i => (((q r).1 i).val : ℂ)))))) ∧
    ∀ r j, restrictPoints E.total (embeddingArrow (conjugateEmbedding K L Ω g)) (label ((p r).2 j)) =
      exp (t.symm ((N : ℂ)⁻¹ • (periodMatrix e t *ᵥ (fun i => (((q r).2 j i).val : ℂ))))) := by
  intro q
  have rows (r : Fin k) :
      g • (x r • Q + label (p r).1) = x r • Q + label (q r).1 ∧
      ∀ j, g • label ((p r).2 j) = label ((q r).2 j) := by
    dsimp only [q, gridPerm_apply]
    constructor
    · rw [smul_add, smul_comm g (x r), map_add, map_nsmul, label_torsionAction,
        label_shiftLabel, smul_sub]
      abel
    · exact fun j => (label_torsionAction label hi ho g _).symm
  let emb := (towerPoints K Ω ℂ E.total).comp (towerPoints K L Ω E.total)
  have hr (r : Fin k) := tangent_row emb e exp ker u Q hQ label hl t (x r)
    (fun i => (((q r).1 i).val : ℤ)) (fun j i => (((q r).2 j i).val : ℤ))
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at hr
  refine ⟨?_, ?_, ?_⟩
  · rw [globalOrdered_product label hi ho Q hf k g (fun r => globalRow (x r) (p r).1 (p r).2)]
    simp only [globalLetter_gridPerm, q]
  · intro r
    rw [← conjugateTower, (rows r).1]
    exact (hr r).1
  · intro r j
    rw [← conjugateTower, (rows r).2]
    exact (hr r).2 j

end Q484.Readout
