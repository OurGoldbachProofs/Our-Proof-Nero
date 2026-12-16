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

theorem conjugate_products (E : VectorExtension A)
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
    (w : Fin k → I → ZMod N) (S : Fin k → I → I → ZMod N) :
    ∃ (a : Fin k → I → ℤ) (B : Fin k → I → I → ℤ),
      globalOrdered label hi ho Q hf k g
        (fun z => ∏ r, globalRow (x r) (w r) (S r) (z r)) =
        (fun z => ∏ r, globalRow (x r) (fun i => (a r i : ZMod N))
          (fun j i => (B r j i : ZMod N)) (z r)) ∧
      (∀ r, restrictPoints E.total (embeddingArrow (conjugateEmbedding K L Ω g))
        (x r • Q + label (w r)) =
        exp (t.symm ((N : ℂ)⁻¹ • ((x r : ℂ) • t u + periodMatrix e t *ᵥ (fun i => (a r i : ℂ)))))) ∧
      ∀ r j, restrictPoints E.total (embeddingArrow (conjugateEmbedding K L Ω g)) (label (S r j)) =
        exp (t.symm ((N : ℂ)⁻¹ • (periodMatrix e t *ᵥ (fun i => (B r j i : ℂ))))) := by
  choose a B hrow hw hS using fun r =>
    conjugate_rows E e exp ker t u Q label hi ho hf hQ hl g (x r) (w r) (S r)
  refine ⟨a, B, ?_, hw, hS⟩
  rw [globalOrdered_product label hi ho Q hf k g (fun r => globalRow (x r) (w r) (S r))]
  simp only [hrow]

end Q484.Readout
