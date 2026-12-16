import Mathlib

/-! The scaled separability tensor in the lattice gluing argument, §6.
The integral coefficients below express the two outside actions in
the basis and the scaled trace-dual basis. -/
namespace Q473Plus.Effect.Splitting

variable {R L V ι : Type*} [Ring R] [AddCommGroup L] [AddCommGroup V]
  [Module R L] [Module R V] [Fintype ι]

def average (b dual : ι → R) (t : V →+ L) : V →+ L where
  toFun v := ∑ i, b i • t (dual i • v)
  map_zero' := by simp
  map_add' x y := by simp only [smul_add, map_add, Finset.sum_add_distrib]

theorem average_linear (b dual : ι → R) (t : V →+ L) (a : R)
    (coeff : ι → ι → ℤ) (left : ∀ i, a * b i = ∑ j, coeff j i • b j)
    (right : ∀ j, dual j * a = ∑ i, coeff j i • dual i) (v : V) :
    average b dual t (a • v) = a • average b dual t v := by
  change ∑ j, b j • t (dual j • a • v) = a • ∑ i, b i • t (dual i • v)
  rw [Finset.smul_sum]
  simp only [← mul_smul, left, right, Finset.sum_smul, map_sum,
    Finset.smul_sum, smul_assoc, map_zsmul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact smul_comm _ _ _

theorem average_projects (b dual : ι → R) (t : V →+ L) (π : L →ₗ[R] V)
    (section_eq : ∀ v, π (t v) = v) (Δ : ℕ)
    (product : ∑ i, b i * dual i = (Δ : R)) (v : V) :
    π (average b dual t v) = Δ • v := by
  change π (∑ i, b i • t (dual i • v)) = Δ • v
  rw [map_sum]
  simp only [map_smul, section_eq, ← mul_smul, ← Finset.sum_smul, product,
    Nat.cast_smul_eq_nsmul]

end Q473Plus.Effect.Splitting
