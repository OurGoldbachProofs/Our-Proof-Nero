import Q484.Readout.PairedCoordinates
import Q484.Readout.GridConjugate

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry Matrix
noncomputable section

variable {K L Ω : Type} [Field K] [Field L] [Field Ω]
  [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
  [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
  [NumberField K] [NumberField L] [FiniteDimensional K L] [IsGalois K L]

def prolongationEquiv (K L Ω : Type) [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    [NumberField K] [NumberField L] [FiniteDimensional K L] [IsGalois K L] :
    (L ≃ₐ[K] L) ≃ (L →ₐ[K] ℂ) := by
  classical
  refine Equiv.ofBijective (conjugateEmbedding K L Ω)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩)
  · intro a b h
    apply AlgEquiv.ext
    intro x
    exact (algebraMap L Ω).injective ((algebraMap Ω ℂ).injective (DFunLike.congr_fun h x))
  · rw [AlgHom.card, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

variable {A : AbelianVariety K} {I V : Type} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module ℂ V] {N : ℕ} [NeZero N]

/-- Logarithms of the marked point and each torsion column at every
prolongation. The row index none denotes the marked point. -/
theorem prolongation_logs (E : VectorExtension A)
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
    (x : ℕ) (p : GridBlock I N) :
    ∃ Y : (L →ₐ[K] ℂ) → Option I → I → ℂ, ∀ φ : L →ₐ[K] ℂ,
      let g := (prolongationEquiv K L Ω).symm φ
      let q := gridPerm label hi ho Q hf x g p
      Y φ none = (N : ℂ)⁻¹ • ((x : ℂ) • t u + periodMatrix e t *ᵥ
        (fun i => ((q.1 i).val : ℂ))) ∧
      (∀ j, Y φ (some j) = (N : ℂ)⁻¹ • (periodMatrix e t *ᵥ
        (fun i => ((q.2 j i).val : ℂ)))) ∧
      restrictPoints E.total (embeddingArrow φ) (x • Q + label p.1) =
        exp (t.symm (Y φ none)) ∧
      ∀ j, restrictPoints E.total (embeddingArrow φ) (label (p.2 j)) =
        exp (t.symm (Y φ (some j))) := by
  let q := fun φ => gridPerm label hi ho Q hf x ((prolongationEquiv K L Ω).symm φ) p
  refine ⟨fun φ j₀ => Option.elim j₀
    ((N : ℂ)⁻¹ • ((x : ℂ) • t u + periodMatrix e t *ᵥ (fun i => (((q φ).1 i).val : ℂ))))
    (fun j => (N : ℂ)⁻¹ • (periodMatrix e t *ᵥ (fun i => (((q φ).2 j i).val : ℂ)))), ?_⟩
  intro φ
  let g := (prolongationEquiv K L Ω).symm φ
  have he : conjugateEmbedding K L Ω g = φ :=
    (prolongationEquiv K L Ω).apply_symm_apply φ
  obtain ⟨_, hw, hS⟩ := grid_conjugate_products E e exp ker t u Q label hi ho hf hQ hl
    g 1 (fun _ => x) (fun _ => p)
  rw [he] at hw hS
  exact ⟨rfl, fun _ => rfl, hw 0, hS 0⟩

end
end Q484.Readout
