import Q484.PositiveSection.Character
import Q484.Readout.GridLogPhase
open Matrix Q484.Readout
namespace Q484.PositiveSection
variable {I V G : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup G] (e : (I → ℂ) ≃ₗ[ℂ] V) (exp : V →+ G)
    (ker : ∀ z : I → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (t : V ≃ₗ[ℂ] (I → ℂ))

include ker in
theorem period_value (H : (I → ℂ) →ₗ[ℂ] ℂ) (m : I → ℤ)
    (hp : ∀ y, H (periodMatrix e t *ᵥ y) =
      2 * Real.pi * Complex.I * ∑ i, (m i : ℂ) * y i) (z : I → ℂ) :
    character e exp m (exp (t.symm z)) = Complex.exp (H z) := by
  have h := hp (e.symm (t.symm z))
  rw [periodMatrix_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
  rw [h]
  simpa only [LinearEquiv.apply_symm_apply, phase] using
    character_exp e exp ker m (e.symm (t.symm z))

include ker in
theorem fibre_value (H : (I → ℂ) →ₗ[ℂ] ℂ) (m : I → ℤ)
    (hp : ∀ y, H (periodMatrix e t *ᵥ y) =
      2 * Real.pi * Complex.I * ∑ i, (m i : ℂ) * y i) (z v : I → ℂ) :
    character e exp m (exp (t.symm z) + exp (t.symm v)) =
      character e exp m (exp (t.symm z)) * Complex.exp (H v) := by
  rw [← map_add, ← map_add, period_value e exp ker t H m hp,
    period_value e exp ker t H m hp, map_add, Complex.exp_add]

include ker in
theorem grid_value {N : ℕ} [NeZero N] (u : V)
    (H : Option I → (I → ℂ) →ₗ[ℂ] ℂ) (m : Option I → I → ℤ) (a : ℤ) (δ : ℂ)
    (hp : ∀ j y, H j (periodMatrix e t *ᵥ y) =
      2 * Real.pi * Complex.I * ∑ i, (m j i : ℂ) * y i)
    (hu : H none (t u) = 2 * Real.pi * Complex.I * a + δ)
    (x : FullGrid I N) :
    Complex.exp (-(x.1.val : ℂ) * δ / N) *
      (∏ j, character e exp (m j) (exp (t.symm (gridLog e t u x j)))) =
      Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue a m x).val / N) := by
  refine Eq.trans ?_ (gridLog_phase_cancel e t u H m a δ hp hu x)
  apply congrArg (fun a : ℂ => Complex.exp (-(x.1.val : ℂ) * δ / N) * a)
  exact Finset.prod_congr rfl fun j _ =>
    period_value e exp ker t (H j) (m j) (hp j) (gridLog e t u x j)
end Q484.PositiveSection
