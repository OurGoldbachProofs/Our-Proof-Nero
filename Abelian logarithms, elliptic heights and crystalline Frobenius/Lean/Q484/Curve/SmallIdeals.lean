import Mathlib

namespace Q484.Curve

theorem quintic_card_lower {R : Type*} [CommRing R] [Nontrivial R] [Finite R]
    (t : R) (ht : t^5 = t^3 + 1) : 4 ≤ Nat.card R := by
  classical
  let _ := Fintype.ofFinite R
  have h0 : t ≠ 0 := by
    intro h
    simp [h] at ht
  have h1 : t ≠ 1 := by
    intro h
    rw [h, one_pow, one_pow] at ht
    exact one_ne_zero (add_left_cancel (ht.symm.trans (add_zero _).symm))
  have s0 : t^2 ≠ 0 := by
    intro h
    apply (one_ne_zero : (1 : R) ≠ 0)
    linear_combination (t^3 - t) * h - ht
  have s1 : t^2 ≠ 1 := by
    intro h
    apply (one_ne_zero : (1 : R) ≠ 0)
    linear_combination t^3 * h - ht
  have st : t^2 ≠ t := by
    intro h
    apply (one_ne_zero : (1 : R) ≠ 0)
    linear_combination (t^3 + t^2) * h - ht
  have hc : ({t^2,t,1,0} : Finset R).card = 4 := by
    simp [Finset.card_insert_of_notMem, s0, s1, st, h0, h1]
  rw [← hc, Nat.card_eq_fintype_card]
  exact Finset.card_le_univ _

/-- The Minkowski representatives of positive norm below four are trivial. -/
theorem quintic_small_ideal {O : Type*} [CommRing O] [Infinite O] [IsDedekindDomain O]
    [Module.Free ℤ O] [Module.Finite ℤ O]
    (t : O) (ht : t^5 = t^3 + 1) (I : Ideal O)
    (h : Ideal.absNorm I < 4) (hp : 0 < Ideal.absNorm I) : I = ⊤ := by
  by_contra hI
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at h hp
  let _ : Finite (O ⧸ I) := Nat.finite_of_card_ne_zero hp.ne'
  let _ : Nontrivial (O ⧸ I) := by
    refine ⟨⟨1, 0, fun e => hI ?_⟩⟩
    apply top_unique
    intro x _
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact (mul_one (Ideal.Quotient.mk I x)).symm.trans
      ((congrArg (fun y : O ⧸ I => Ideal.Quotient.mk I x * y) e).trans (mul_zero _))
  exact (not_lt_of_ge (quintic_card_lower (Ideal.Quotient.mk I t)
    (by simpa only [map_pow, map_add, map_one] using congrArg (Ideal.Quotient.mk I) ht))) h

end Q484.Curve

