import Q484.Readout.ShiftCharacter

namespace Q484.Readout
open Q484.Smooth

theorem shiftInjective {G L : Type*} [AddGroup G] [Field L] {N d : ℕ} [NeZero N]
    (τ : L →+* ℂ) (q : Multiplicative G ≃* Multiplicative (Fin d → ZMod N))
    (H : (Fin d → ZMod N) → G → ZMod N)
    (h₁ : ∀ u v y, H (u+v) y = H u y + H v y)
    (hnd : ∀ u, (∀ y, H u y = 0) → u = 0)
    (χ : Multiplicative G → Multiplicative G →* Lˣ)
    (hφ : ∀ (hq : Function.Bijective (fun x => (q x).toAdd)) u (y : Multiplicative G),
        τ (globalShiftChar χ (fun x => (q x).toAdd) hq u y : L) =
          Complex.exp (2 * Real.pi * Complex.I * ((H u y.toAdd).val : ℂ) / N)) :
    Function.Injective χ := by
  have hq : Function.Bijective (fun x => (q x).toAdd) := q.bijective
  let e := Equiv.ofBijective (fun x => (q x).toAdd) hq
  have he (x : Multiplicative G) (y : G) :
      τ (χ x (Multiplicative.ofAdd y) : L) =
        Complex.exp (2 * Real.pi * Complex.I / N) ^ (H (e x) y).val := by
    have h := hφ hq (e x) (Multiplicative.ofAdd y)
    change τ (χ (e.symm (e x)) (Multiplicative.ofAdd y) : L) =
      Complex.exp (2 * Real.pi * Complex.I * ((H (e x) y).val : ℂ) / N) at h
    rw [e.symm_apply_apply] at h
    rw [h, ← Complex.exp_nat_mul]
    congr 1
    ring
  intro x z hx
  apply e.injective
  apply sub_eq_zero.mp
  apply hnd
  intro y
  have hp := he x y
  rw [hx, he z y] at hp
  have hw : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / N)) N :=
    Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  have hv := hw.pow_inj (ZMod.val_lt (H (e z) y)) (ZMod.val_lt (H (e x) y)) hp
  have hh : H (e z) y = H (e x) y := by
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun a : ℕ => (a : ZMod N)) hv
  suffices H (e x - e z) y + H (e z) y = 0 + H (e z) y from add_right_cancel this
  rw [← h₁, sub_add_cancel, zero_add, hh]

end Q484.Readout
