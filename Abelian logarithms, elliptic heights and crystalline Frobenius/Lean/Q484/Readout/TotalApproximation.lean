import Q484.Readout.TotalCharacter
import Q484.Readout.SectionLiftPoint
import Q484.Readout.FibreApproximation
import Q484.Projection.TotalDifference

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry Q484.PositiveSection Q484.Projection Matrix MvPolynomial
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} (E : VectorExtension A)

theorem totalApproximation {J σ V Y : Type} [Fintype J] [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (e : (Fin n → ℂ) ≃ₗ[ℂ] V) (exp : V →+ E.ambientPoints ℂ)
    (onto : Function.Surjective exp)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (H : J → (Fin n → ℂ) →ₗ[ℂ] ℂ) (m : J → Fin n → ℤ)
    (hp : ∀ j y, H j (periodMatrix e t *ᵥ y) =
      2 * Real.pi * Complex.I * ∑ i, (m j i : ℂ) * y i)
    (u : (Fin E.degree → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (hu : ∀ w, exp (e (u w)) = E.ambientKernel ℂ w)
    (index : J → Fin E.degree → σ) (z : Y → σ → ℂ)
    {U : A.variety.left.Opens} (hU : IsAffineOpen U) (δ : Γ(A.variety.left,U))
    (s : U.toScheme ⟶ E.total.left) (hs : s ≫ E.projection.left = U.ι)
    (hbase : hU.isoSpec.inv ≫ U.ι ≫ A.variety.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.variety.left, U))))
    (a : Y → J → (Over.mk (fieldSpecMap K ℂ) ⟶ E.total))
    (ha : ∀ x j, (a x j).left (⊥ : PrimeSpectrum ℂ) ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ)
    (hz : ∀ x j i, z x (index j i) = ambientEval _ (a x j) (ha x j)
      ((totalEquiv E hU δ s hs).symm (X i)))
    (P : MvPolynomial σ ℂ) (M : ℕ) {W B A₀ H₀ : ℝ}
    (hH : 0 ≤ H₀) (hP : ∀ v, (∀ i, ‖v i‖ = 1) → ‖eval v P‖ ≤ B)
    (hW : ∀ x j k, ‖z x (index j k)‖ ≤ W) :
    let T := (e.trans t).toLinearMap.comp u
    let R := ∑ j, ∑ k, ‖(H j).comp T (Pi.single k 1)‖
    let f := fun x => ∏ j, character e exp (m j)
      (E.chartLiftPoint hU hbase s hs (ambientEval U (a x j ≫ E.projection)
        (A.variety.left.basicOpen_le δ (ha x j))))
    (∀ x, ‖f x‖ ≤ A₀) →
    (∀ x, ‖eval (z x) P - f x‖ ≤ H₀ * (1 / 2 : ℝ)^M) →
    8 * (R * W) ≤ (M : ℝ) →
    ∃ Q : MvPolynomial σ ℂ, Q.totalDegree ≤ P.totalDegree + M ∧
      (∀ v, (∀ i, ‖v i‖ = 1) → ‖eval v Q‖ ≤ B * Real.exp R) ∧
      ∀ x, ‖eval (z x) Q - ∏ j, character e exp (m j) (Additive.ofMul (a x j))‖ ≤
        (H₀ * Real.exp (R * W) + 2 * A₀) * (1 / 2 : ℝ)^M := by
  intro T R f hf he hsize
  have ht (x : Y) : f x * Complex.exp (eval (z x) (fibreLinear index (fun j => (H j).comp T))) =
      ∏ j, character e exp (m j) (Additive.ofMul (a x j)) := by
    refine Eq.trans ?_ (totalCharacter E e exp onto ker t H m hp u hu index (z x)
      hU δ s hs (a x) (ha x) (hz x))
    refine congrArg (fun c : ℂ => c * Complex.exp
      (eval (z x) (fibreLinear index (fun j => (H j).comp T)))) ?_
    refine Finset.prod_congr rfl fun j _ => ?_
    exact congrArg (character e exp (m j)) (sectionLiftPoint E hU hbase δ s hs
      (a x j) (ha x j) (A.variety.left.basicOpen_le δ (ha x j))).symm
  obtain ⟨Q,hd,hq,herr⟩ := fibreApproximation index (fun j => (H j).comp T) P M z f
    (fun x => ∏ j, character e exp (m j) (Additive.ofMul (a x j))) (fun _ => True)
    hH hP (fun x _ => hW x) (fun x _ => hf x) (fun x _ => he x) (fun x _ => ht x) hsize
  exact ⟨Q,hd,hq,fun x => herr x trivial⟩

end Q484.Readout
