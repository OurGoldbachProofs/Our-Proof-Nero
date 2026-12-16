import Q473Plus.Exact.DynkinLetters

namespace Q473Plus.Exact
open Q473Plus.Lie Q473Plus.Cad NormedSpace

def degreeEquiv (count : ℕ → ℕ) (n : ℕ) :
    ((fun i : Σ d, Fin (count d) => i.1) ⁻¹' {n} : Set (Σ d, Fin (count d))) ≃
      Fin (count n) where
  toFun i := (show i.val.1 = n from i.property) ▸ i.val.2
  invFun i := ⟨⟨n,i⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨d,i⟩,hd⟩
    change d = n at hd
    subst d
    rfl
  right_inv := by intro i; rfl

variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [Module ℤ_[p] A] [IsScalarTower ℤ_[p] ℚ_[p] A]
    [Module.IsTorsionFree ℤ_[p] A] [ContinuousSMul ℤ_[p] A]
    [CompleteSpace A] [NonarchimedeanAddGroup A]

theorem dynkinCoefficients (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (jac : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))
    (P : Submodule ℤ_[p] A) (fg : P.FG)
    (power : ∀ x ∈ P, ∀ y ∈ P, B x y ∈ scaled (p : ℤ_[p]) 12 P)
    (x y : A) (hx : x ∈ P) (hy : y ∈ P)
    (hr : 0 < (expSeries ℚ_[p] A).radius) (product low : A)
    (right : exp (matrixLog hr product) = product)
    (coeff : ℕ → A) (analytic : HasSum coeff (matrixLog hr product - low))
    (count : ℕ → ℕ) (word : ∀ n, Fin (count n) → DynkinTerm n)
    (dynkin : ∀ n, coeff n = ∑ i, (word n i).value B x y) :
    ∃ (w : A) (f : (Σ n, Fin (count n)) → A), product = exp (low + w) ∧ HasSum f w ∧
      ∀ i, higherWord B p (Submodule.span ℤ_[p] {x,y}) 0 (f i) := by
  let f := fun i : Σ n, Fin (count n) => (word i.1 i.2).value B x y
  refine ⟨∑' i, f i,f,dynkinEvaluate B jac P fg power x y hx hy f Sigma.fst
    (finiteDegree count) (fun i => (word i.1 i.2).value_spec B x y) hr product low right
    coeff analytic ?_⟩
  intro n
  rw [dynkin,← (degreeEquiv count n).symm.tsum_eq (fun i => f i.val),tsum_fintype]
  rfl

end Q473Plus.Exact
