import Q473Plus.Effect.TraceDual
import Q473Plus.Effect.Splitting

namespace Q473Plus.Effect

open TraceDual Splitting

/-- A section up to the absolute regular discriminant, starting from
the multiplication table and an additive section of the quotient. -/
theorem integralSection {R ι L V : Type*} [Ring R] [Fintype ι] [DecidableEq ι]
    [AddCommGroup L] [AddCommGroup V] [Module R L] [Module R V]
    (b : ι → R) (tr : R →+ ℤ)
    (expansion : ∀ x : R, ∃ c : ι → ℤ, x = ∑ i, c i • b i)
    (cyclic : ∀ x y, tr (x * y) = tr (y * x))
    (hn : (gram b tr).det ≠ 0)
    (coeff : ι → ι → ι → ℤ)
    (mult : ∀ j i, b j * b i = ∑ k, coeff j k i • b k)
    (regular : ∀ j, tr (b j) = ∑ i, coeff j i i)
    (π : L →ₗ[R] V) (t : V →+ L) (ht : ∀ v, π (t v) = v) :
    ∃ s : V →ₗ[R] L, ∀ v, π (s v) = (gram b tr).det.natAbs • v := by
  have sep := separation b tr expansion cyclic hn
  have prod := TraceDual.product b (scaledDual b tr) tr (gram b tr).det.natAbs
    (pairing b tr) sep cyclic coeff mult regular
  let s := average b (scaledDual b tr) t
  have lin (a : R) (v : V) : s (a • v) = a • s v := by
    choose c hc using fun i => expansion (a * b i)
    let C : ι → ι → ℤ := fun j i => c i j
    have hC : ∀ i, a * b i = ∑ j, C j i • b j := hc
    have right := transpose_action b (scaledDual b tr) tr
      ((gram b tr).det.natAbs : ℤ) (pairing b tr) sep a C hC
    exact average_linear b (scaledDual b tr) t a C hC right v
  refine ⟨{ toFun := s, map_add' := s.map_add, map_smul' := lin }, ?_⟩
  exact average_projects b (scaledDual b tr) t π ht _ prod

end Q473Plus.Effect
