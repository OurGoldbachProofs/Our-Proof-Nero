import Q484.Readout.ConjugateTower
import Q484.Readout.GlobalRows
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

theorem conjugate_rows (E : VectorExtension A)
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
    (g : L ≃ₐ[K] L) (x : ℕ) (w : I → ZMod N) (S : I → I → ZMod N) :
    ∃ (a : I → ℤ) (B : I → I → ℤ),
      globalLetter label hi ho Q hf g (globalRow x w S) =
        globalRow x (fun i => (a i : ZMod N)) (fun j i => (B j i : ZMod N)) ∧
      restrictPoints E.total (embeddingArrow (conjugateEmbedding K L Ω g)) (x • Q + label w) =
        exp (t.symm ((N : ℂ)⁻¹ • ((x : ℂ) • t u + periodMatrix e t *ᵥ (fun i => (a i : ℂ))))) ∧
      ∀ j, restrictPoints E.total (embeddingArrow (conjugateEmbedding K L Ω g)) (label (S j)) =
        exp (t.symm ((N : ℂ)⁻¹ • (periodMatrix e t *ᵥ (fun i => (B j i : ℂ))))) := by
  obtain ⟨v, M, hv, hM, hrow⟩ := globalLetter_rows label hi ho Q hf g x w S
  let a : I → ℤ := fun i => (v i).val
  let B : I → I → ℤ := fun j i => (M j i).val
  have ha : (fun i => (a i : ZMod N)) = v := by
    funext i
    simp only [a, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hB : (fun j i => (B j i : ZMod N)) = M := by
    funext j i
    simp only [B, Int.cast_natCast, ZMod.natCast_zmod_val]
  let k := (towerPoints K Ω ℂ E.total).comp (towerPoints K L Ω E.total)
  obtain ⟨h1,h2⟩ := tangent_row k e exp ker u Q hQ label hl t x a B
  refine ⟨a, B, by rw [ha, hB, hrow], ?_, ?_⟩
  · rw [← conjugateTower, hv, ← ha]
    exact h1
  · intro j
    rw [← conjugateTower, hM, ← hB]
    exact h2 j

end Q484.Readout
