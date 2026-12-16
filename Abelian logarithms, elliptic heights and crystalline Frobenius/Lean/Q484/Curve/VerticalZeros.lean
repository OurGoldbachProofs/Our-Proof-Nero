import Q484.Curve.Vertical
import Q484.Curve.GenericZeros

namespace Q484.Curve
open MvPolynomial Module

/-- Count the original fibres in Y while measuring the rank only after
rationalization in W. The cover estimate is applied after finite rank
has been established by the vertical tangent argument. -/
theorem commonZeros_vertical_bound {A X Y k K F ρ : Type*}
    [AddCommGroup A] [AddCommGroup Y] [Field k] [Infinite k] [Field K] [Field F]
    [Algebra k K] [Algebra k F] [Fintype ρ]
    (Γ : AddSubgroup A) (f : X → A) (q : A →+ Y)
    (L : A →+ (ρ → K)) (N : A →+ (ρ → F))
    (params : ∀ S : Set A, S.Finite →
      ∃ (n : ℕ) (M : Matrix ρ S (MvPolynomial (Fin n) k))
        (x : Fin n → K) (y : Fin n → F),
        AlgebraicIndependent k x ∧ AlgebraicIndependent k y ∧
        M.map (aeval x) = Matrix.of (fun i (j : S) => L j i) ∧
        M.map (aeval y) = Matrix.of (fun i (j : S) => N j i))
    {B W σ ι : Type*} [Fintype ι] [AddCommGroup B] [Module ℚ B]
    [AddCommGroup W] [Module ℚ W] (rat : Y →+ W)
    (M : Matrix ρ ι (MvPolynomial σ k)) {x : σ → K} (hx : AlgebraicIndependent k x)
    (D : Submodule ℚ (B →ₗ[ℚ] W)) [FiniteDimensional ℚ D]
    (P : B) (U : W → Submodule k (ρ → k))
    (G : W → Submodule ℚ (B × W))
    (T : W → Submodule k ((σ → k) × (ρ → k)))
    (onto : ∀ v ∈ rat '' (q '' logPreimage Γ L K), ∀ y, ∃ z, (y, z) ∈ T v)
    (vertical : ∀ v ∈ rat '' (q '' logPreimage Γ L K), ∀ w ∈ U v, ((0 : σ → k), w) ∈ T v)
    (bound : ∀ v ∈ rat '' (q '' logPreimage Γ L K), ∀ y z, (y, z) ∈ T v →
      finrank k (columnsAt M y ⊔ Submodule.span k {z} : Submodule k (ρ → k)) ≤
        finrank K (columnsAt M x))
    (multiple : ∀ v ∈ rat '' (q '' logPreimage Γ L K),
      ∃ a : ℚ, a ≠ 0 ∧ (a • P, a • v) ∈ G v)
    (isogeny : ∀ v ∈ rat '' (q '' logPreimage Γ L K),
      (∀ w ∈ U v, (fun i => algebraMap k K (w i)) ∈ columnsAt M x) →
      (∀ u : W, ((0 : B), u) ∈ G v → u = 0) ∧
      ∃ d : D, ∀ b : B, (b, d.val b) ∈ G v)
    (points : Finset Y) (group : Y → AddSubgroup Y)
    (degree : ℕ) (c : ℝ) (hc : 1 ≤ c)
    (ggk : FiniteDimensional ℚ (Submodule.span ℚ (rat '' (q '' logPreimage Γ L K))) →
      (points.card : ℝ) ≤ c ^ (1 + finrank ℚ (Submodule.span ℚ (rat '' (q '' logPreimage Γ L K)))))
    (cover : ∀ y ∈ Set.range (q ∘ f) ∩ (q '' logPreimage Γ L K),
      ∃ z ∈ points, y - z ∈ group z)
    (fills : ∀ z ∈ points, group z ≠ ⊥ → ∀ x, q (f x) - z ∈ group z)
    (proper : ∀ z ∈ points, group z ≠ ⊥ → group z ≠ ⊤)
    (generates : ∀ z ∈ points, (∀ x y, q (f x) - q (f y) ∈ group z) → group z = ⊤)
    (support : Y → Finset X) (order : Y → X → ℕ)
    (pullback : ∀ y ∈ points, ∀ x, q (f x) = y → x ∈ support y)
    (positive : ∀ y ∈ points, ∀ x ∈ support y, 1 ≤ order y x)
    (total : ∀ y ∈ points, ∑ x ∈ support y, order y x = degree) :
    commonZeros Γ f L K = commonZeros Γ f N F ∧
    (commonZeros Γ f L K).Finite ∧
    ((commonZeros Γ f L K).ncard : ℝ) ≤ degree * c ^ (1 + finrank ℚ D) := by
  have hr := vertical_evaluation_bound M hx D P (rat '' (q '' logPreimage Γ L K)) U G
    (fun v hv => projection_fibre_bound M x (T v) (U v) (onto v hv) (vertical v hv)
      (bound v hv)) multiple isogeny
  exact commonZeros_generic_bound Γ f q L N params points group degree _ _ c hc
    hr.2 (ggk hr.1) cover fills proper generates support order pullback positive total

end Q484.Curve
