import Q484.Curve.CommonZeros
import Q484.Curve.Generic

namespace Q484.Curve
open MvPolynomial

/-- §12. Common log parameters identify the zero sets before the quotient
cover is counted. Only the first place needs a cover and pullback data. -/
theorem commonZeros_generic_bound {A X Y k K F ρ : Type*}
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
    (points : Finset Y) (group : Y → AddSubgroup Y)
    (degree rank homRank : ℕ) (c : ℝ) (hc : 1 ≤ c) (hr : rank ≤ homRank)
    (ggk : (points.card : ℝ) ≤ c ^ (1 + rank))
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
    ((commonZeros Γ f L K).ncard : ℝ) ≤ degree * c ^ (1 + homRank) := by
  have e := common_generic_span Γ L N params
  have h := commonZeros_uniform_bound (K := K) (F := K) Γ f q L L rfl
    (fun _ => rfl) points group degree rank homRank c hc hr ggk cover fills proper
    generates support order pullback positive total
  refine ⟨?_, h.2⟩
  rw [commonZeros_eq, commonZeros_eq, e]

end Q484.Curve
