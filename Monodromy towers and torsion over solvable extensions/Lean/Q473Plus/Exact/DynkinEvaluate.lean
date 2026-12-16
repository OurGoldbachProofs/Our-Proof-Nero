import Q473Plus.Exact.DynkinTail
import Q473Plus.Cad.MatrixLog

namespace Q473Plus.Exact
open Q473Plus.Lie Q473Plus.Cad NormedSpace
variable {p : ℕ} [Fact p.Prime] {A I : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [Module ℤ_[p] A] [IsScalarTower ℤ_[p] ℚ_[p] A]
    [Module.IsTorsionFree ℤ_[p] A] [ContinuousSMul ℤ_[p] A]
    [CompleteSpace A] [NonarchimedeanAddGroup A]

theorem dynkinEvaluate (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (jac : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))
    (P : Submodule ℤ_[p] A) (fg : P.FG)
    (power : ∀ x ∈ P, ∀ y ∈ P, B x y ∈ scaled (p : ℤ_[p]) 12 P)
    (x y : A) (hx : x ∈ P) (hy : y ∈ P)
    (f : I → A) (j : I → ℕ) (finite : ∀ n, (j ⁻¹' {n}).Finite)
    (terms : let L := Submodule.span ℤ_[p] ({x,y} : Set A)
      ∀ i, ∃ u ∈ L, ∃ v ∈ L, ∃ zs : List A, (∀ z ∈ zs, z ∈ L) ∧
      ∃ (m : List ℕ) (k d : ℕ), m.sum = j i ∧ zs.length + 2 = j i ∧ 0 < k ∧
        k ≤ j i ∧ 3 ≤ j i ∧ d = j i*k*(m.map Nat.factorial).prod ∧
        (d : ℤ_[p]) • f i = nested B u v zs)
    (hr : 0 < (expSeries ℚ_[p] A).radius) (product low : A)
    (right : exp (matrixLog hr product) = product)
    (coeff : ℕ → A) (analytic : HasSum coeff (matrixLog hr product - low))
    (dynkin : ∀ n, coeff n = ∑' i : j ⁻¹' {n}, f i) :
    product = exp (low + ∑' i, f i) ∧ HasSum f (∑' i, f i) ∧
      ∀ i, higherWord B p (Submodule.span ℤ_[p] {x,y}) 0 (f i) := by
  obtain ⟨sum,words⟩ := dynkinTail B jac P fg power x y hx hy f j finite terms
  refine ⟨?_,sum,words⟩
  have h := sum.tsum_fiberwise j
  rw [← funext dynkin] at h
  rw [h.unique analytic,add_comm low,sub_add_cancel,right]

end Q473Plus.Exact
