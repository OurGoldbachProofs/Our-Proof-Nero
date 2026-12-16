import Q484.Readout.FourierLift
import Q484.Main.Orbit

namespace Q484.Readout
open Q484.Smooth Q484.Main
noncomputable section

variable {R Λ : Type} [Fintype R] [DecidableEq R] {N : ℕ} [NeZero N]

def finitePairing (v : R → ZMod N) : (R → ZMod N) →ₗ[ZMod N] ZMod N where
  toFun y := ∑ i, y i * v i
  map_add' x y := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

def tangentPairing (H : R → ℂ) : (R → ℤ) →+ ℂ where
  toFun x := ∑ i, (x i : ℂ) * H i
  map_zero' := by simp
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]

theorem tangentPairing_single (H : R → ℂ) (p : R) (u : ℤ) :
    tangentPairing H (Pi.single p u) = u * H p := by
  change (∑ i, ((Pi.single p u : R → ℤ) i : ℂ) * H i) = _
  rw [Finset.sum_eq_single p]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

theorem finitePairing_single (v : R → ZMod N) (p : R) :
    finitePairing v (Pi.single p 1) = v p := by
  change (∑ i, (Pi.single p 1 : R → ZMod N) i * v i) = _
  rw [Finset.sum_eq_single p]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

theorem grid_phase_direction (v : Λ → R → ZMod N) (H : R → ℂ) (p : R) :
    phaseDirection (fun j => fourierLift (finitePairing (v j))) (tangentPairing H)
      (Pi.single p 1) =
      fun j => (-(2 * (Real.pi : ℂ) * Complex.I * (v j p).val / N), -H p) := by
  rw [fourierLift_direction (fun j => finitePairing (v j))]
  simp only [finitePairing_single, tangentPairing_single, Int.cast_one, one_mul]

theorem grid_full_column (J : ℕ) (v : Λ → R → ZMod N) (H : R → ℂ)
    (x : R → ℤ) (i : Fin J × Λ) :
    fullColumn J (fun j => fourierLift (finitePairing (v j))) (tangentPairing H) x i =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (∑ p, (x p : ZMod N) * v i.2 p).val / N) *
      characterJet J (∑ p, (x p : ℂ) * H p) i.1 := by
  unfold fullColumn
  rw [fourierLift_exp]
  rfl

end
end Q484.Readout
