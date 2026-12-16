import Q484.Readout.ActualGrid

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry Matrix
noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]
  {N : ℕ} [NeZero N]

def gridBlock {G : Type} [AddCommGroup G] (Q : G)
    (label : (I → ZMod N) →+ G) (x : FullGrid I N) : Option I → G
  | none => x.1.val • Q + label x.2.1
  | some j => label (x.2.2 j)

def gridLog (e : (I → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (I → ℂ)) (u : V)
    (x : FullGrid I N) : Option I → I → ℂ
  | none => (N : ℂ)⁻¹ • (((x.1.val : ℂ) • t u) + periodMatrix e t *ᵥ
      (fun i => ((x.2.1 i).val : ℂ)))
  | some j => (N : ℂ)⁻¹ • (periodMatrix e t *ᵥ (fun i => ((x.2.2 j i).val : ℂ)))

variable {K L Ω : Type} [Field K] [Field L] [Field Ω]
  [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
  [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
  {A : AbelianVariety K}

set_option maxHeartbeats 1200000 in
theorem grid_tube (E : VectorExtension A)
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
    (g : L ≃ₐ[K] L) (x : FullGrid I N) (j : Option I) (z : I → ℂ) :
    restrictPoints E.total (embeddingArrow (conjugateEmbedding K L Ω g))
        (gridBlock Q label x j) + exp (t.symm z) =
      exp (t.symm (gridLog e t u (fullGridPerm label hi ho Q hf g x) j + z)) := by
  obtain ⟨_,_,_,_,hy,hs⟩ :=
    actual_grid_action E e exp ker t u Q label hi ho hf hQ hl 1 g (fun _ => x)
  rw [map_add, map_add]
  apply congrArg (fun y => y + exp (t.symm z))
  cases j with
  | none => exact hy 0
  | some i => exact hs 0 i

end
end Q484.Readout
