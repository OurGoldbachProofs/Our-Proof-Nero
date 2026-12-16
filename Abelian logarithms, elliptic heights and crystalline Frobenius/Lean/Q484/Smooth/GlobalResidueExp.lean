import Mathlib

namespace Q484.Smooth

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] {d N : ℕ} [NeZero N]

private theorem residueExpTerm (n : ℕ) (u : ZMod N) :
    Complex.exp ((n : ℂ) * (-(2 * (Real.pi : ℂ) * Complex.I * u.val / N))) =
      ZMod.stdAddChar (-((n : ZMod N) * u)) := by
  have he : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * u.val / N) =
      ZMod.stdAddChar u := by rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  rw [show -((n : ZMod N) * u) = (-(n : ℤ)) • u by
    rw [zsmul_eq_mul, Int.cast_neg, Int.cast_natCast, neg_mul]]
  rw [AddChar.map_zsmul_eq_zpow, ← he, ← Complex.exp_int_mul,
    Int.cast_neg, Int.cast_natCast, neg_mul, mul_neg]

variable (x : α × β → Fin d → ℕ) (l : (α → Option (β × Fin d)) → ZMod N)

theorem globalResidueExp :
    Complex.exp (∑ a : α → Option (β × Fin d),
      (∏ t, (a t).elim 1 (fun p => (x (t,p.1) p.2 : ℂ))) *
        (-(2 * (Real.pi : ℂ) * Complex.I * (l a).val / N))) =
      ZMod.stdAddChar (-(∑ a : α → Option (β × Fin d),
        (∏ t, (a t).elim 1 (fun p => (x (t,p.1) p.2 : ZMod N))) * l a)) := by
  classical
  rw [← Finset.sum_neg_distrib]
  induction (Finset.univ : Finset (α → Option (β × Fin d))) using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.exp_add,
      AddChar.map_add_eq_mul, ih]
    have hc (R : Type) [CommSemiring R] :
        (∏ t, (a t).elim 1 (fun p => (x (t,p.1) p.2 : R))) =
        ((∏ t, (a t).elim 1 (fun p => x (t,p.1) p.2) : ℕ) : R) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun t _ => ?_
      cases a t <;> simp
    rw [hc ℂ, hc (ZMod N), residueExpTerm]

theorem globalResidueExp_signed (s : ℤ) :
    Complex.exp ((s : ℂ) * (∑ a : α → Option (β × Fin d),
      (∏ t, (a t).elim 1 (fun p => (x (t,p.1) p.2 : ℂ))) *
        (-(2 * (Real.pi : ℂ) * Complex.I * (l a).val / N)))) =
      ZMod.stdAddChar (-(∑ a : α → Option (β × Fin d),
        (∏ t, (a t).elim 1 (fun p => (x (t,p.1) p.2 : ZMod N))) * l a)) ^ s := by
  rw [Complex.exp_int_mul, globalResidueExp x l]

end Q484.Smooth
