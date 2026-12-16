import Q484.Readout.ActualGrid
import Q484.Readout.ConjugatePhase

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry Q484.Main Q484.Quant Matrix

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ] [IsAlgClosed Ω]
    {A : AbelianVariety K} {I V : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℂ V] {N : ℕ} [NeZero N]

set_option maxHeartbeats 1600000 in
theorem actual_level_grid (E : VectorExtension A)
    (L : IntermediateField K Ω) [NumberField L] (hroot : ∀ z : Ω, z ^ N = 1 → z ∈ L)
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
    (k : ℕ) :
    ∃ ζ : L, IsPrimitiveRoot ζ N ∧
      towerEmbedding L ζ = Complex.exp (2 * Real.pi * Complex.I / N) ∧
    ∀ g : L ≃ₐ[K] L, ∃ κ : (ZMod N)ˣ, g ζ = ζ ^ (κ : ZMod N).val ∧
    (∀ (f : Fin k → (Letter I → ZMod N) →ₗ[ZMod N] ZMod N)
        (v : (Fin k → Letter I) → ZMod N),
      let a := frequencyPair (fun r => frequencyAction (globalLetter label hi ho Q hf) κ g (f r))
        ((κ ^ (1 - (k : ℤ))) • (globalOrdered label hi ho Q hf k g v))
      orbitEmbedding (towerEmbedding L) g (ζ ^ (frequencyPair f v).val) =
        Complex.exp (2 * Real.pi * Complex.I * a.val / N)) ∧
    ∀ p : Fin k → FullGrid I N,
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
  obtain ⟨ζ, hp, hz, hκ⟩ := levelRoot L N hroot
  refine ⟨ζ, hp, hz, fun g => ?_⟩
  obtain ⟨κ, hg⟩ := hκ g
  refine ⟨κ, hg, ?_, actual_grid_action E e exp ker t u Q label hi ho hf hQ hl k g⟩
  intro f v
  exact conjugate_phase L ζ hp.pow_eq_one hz (globalLetter label hi ho Q hf) g κ hg k f v

end Q484.Readout
