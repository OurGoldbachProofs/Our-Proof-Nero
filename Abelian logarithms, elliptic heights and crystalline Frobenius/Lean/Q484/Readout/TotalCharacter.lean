import Q484.Readout.FibreCharacter
import Q484.Projection.TotalDifference

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry Q484.PositiveSection Q484.Projection Matrix MvPolynomial
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} (E : VectorExtension A)

theorem totalCharacter {J σ V : Type} [Fintype J] [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (e : (Fin n → ℂ) ≃ₗ[ℂ] V) (exp : V →+ E.ambientPoints ℂ)
    (onto : Function.Surjective exp)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (H : J → (Fin n → ℂ) →ₗ[ℂ] ℂ) (m : J → Fin n → ℤ)
    (hp : ∀ j y, H j (periodMatrix e t *ᵥ y) =
      2 * Real.pi * Complex.I * ∑ i, (m j i : ℂ) * y i)
    (u : (Fin E.degree → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (hu : ∀ w, exp (e (u w)) = E.ambientKernel ℂ w)
    (index : J → Fin E.degree → σ) (z : σ → ℂ)
    {U : A.variety.left.Opens} (hU : IsAffineOpen U) (δ : Γ(A.variety.left,U))
    (s : U.toScheme ⟶ E.total.left) (hs : s ≫ E.projection.left = U.ι)
    (a : J → (Over.mk (fieldSpecMap K ℂ) ⟶ E.total))
    (ha : ∀ j, (a j).left (⊥ : PrimeSpectrum ℂ) ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ)
    (hz : ∀ j i, z (index j i) = ambientEval _ (a j) (ha j)
      ((totalEquiv E hU δ s hs).symm (X i))) :
    let T := (e.trans t).toLinearMap.comp u
    let b := fun j => totalBasePoint E δ (a j) (ha j) ≫ restrictedSection E δ s hs
    (∏ j, character e exp (m j) (Additive.ofMul (b j))) *
      Complex.exp (eval z (fibreLinear index (fun j => (H j).comp T))) =
      ∏ j, character e exp (m j) (Additive.ofMul (a j)) := by
  intro T b
  have hab (j : J) : a j ≫ E.projection = b j ≫ E.projection := by
    unfold b
    rw [Category.assoc, restrictedSection_projection, totalBasePoint_projection]
  exact fibreCharacter E e exp onto ker t H m hp u hu index z a b hab
    (fun j i => (hz j i).trans (totalVector_eval E hU δ s hs (a j) (ha j) i))

end Q484.Readout

