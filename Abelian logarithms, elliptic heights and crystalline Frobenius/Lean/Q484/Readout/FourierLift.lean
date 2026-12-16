import Q484.Smooth.FullPhase

namespace Q484.Readout
open Q484.Smooth
noncomputable section

variable {R Λ : Type*} [Fintype R] [DecidableEq R] {N : ℕ} [NeZero N]

def fourierInteger (l : (R → ZMod N) →ₗ[ZMod N] ZMod N) : (R → ℤ) →+ ℤ where
  toFun x := ∑ i, x i * (l (Pi.single i 1)).val
  map_zero' := by simp
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]

theorem fourierInteger_mod (l : (R → ZMod N) →ₗ[ZMod N] ZMod N) (x : R → ℤ) :
    (fourierInteger l x : ZMod N) = l (fun i => (x i : ZMod N)) := by
  have e : (fun i => (x i : ZMod N)) =
      ∑ i, (x i : ZMod N) • (Pi.single i 1 : R → ZMod N) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne (Ne.symm hi)]
    · simp
  rw [e, map_sum]
  simp [fourierInteger, ZMod.natCast_zmod_val]

def fourierLift (l : (R → ZMod N) →ₗ[ZMod N] ZMod N) : (R → ℤ) →+ ℂ where
  toFun x := 2 * (Real.pi : ℂ) * Complex.I * (fourierInteger l x : ℂ) / N
  map_zero' := by simp
  map_add' x y := by simp [mul_add, add_div]

theorem fourierLift_exp (l : (R → ZMod N) →ₗ[ZMod N] ZMod N) (x : R → ℤ) :
    Complex.exp (fourierLift l x) = Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (l (fun i => (x i : ZMod N))).val / N) := by
  let y := l (fun i => (x i : ZMod N))
  have hz : ((fourierInteger l x - (y.val : ℤ) : ℤ) : ZMod N) = 0 := by
    rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, fourierInteger_mod]
    exact sub_self y
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hz
  have he := sub_eq_iff_eq_add.mp hk
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  change Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (fourierInteger l x : ℂ) / N) =
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * y.val / N)
  rw [he, ← mul_one (Complex.exp (_ * (y.val : ℂ) / N)),
    ← Complex.exp_int_mul_two_pi_mul_I k, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  <;> ring

theorem fourierLift_single (l : (R → ZMod N) →ₗ[ZMod N] ZMod N) (p : R) (u : ℤ) :
    fourierLift l (Pi.single p u) = 2 * (Real.pi : ℂ) * Complex.I *
      ((u : ℂ) * (l (Pi.single p 1)).val) / N := by
  have e : fourierInteger l (Pi.single p u) = u * (l (Pi.single p 1)).val := by
    change (∑ i, (Pi.single p u : R → ℤ) i * (l (Pi.single i 1)).val) = _
    rw [Finset.sum_eq_single p]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp
  simp [fourierLift, e]

theorem fourierLift_direction (l : Λ → (R → ZMod N) →ₗ[ZMod N] ZMod N)
    (b : (R → ℤ) →+ ℂ) (p : R) :
    phaseDirection (fun j => fourierLift (l j)) b (Pi.single p 1) =
      fun j => (-(2 * (Real.pi : ℂ) * Complex.I * (l j (Pi.single p 1)).val / N),
        -b (Pi.single p 1)) := by
  funext j
  simp only [phaseDirection, map_neg, fourierLift_single, Int.cast_one, one_mul]

end
end Q484.Readout
