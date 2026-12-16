import Q484.Readout.Basis

namespace Q484.Readout

theorem archRelabel {G V : Type*} [AddCommGroup G] [AddCommGroup V] [Module ℂ V]
    {n N : ℕ} [NeZero N] (period : (Fin n → ℂ) ≃ₗ[ℂ] V)
    (exp : V →+ G) (onto : Function.Surjective exp)
    (ker : ∀ z : Fin n → ℂ, exp (period z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (Q : G) (mark : V) (hQ : N • Q = exp mark)
    (label : (Fin n → ZMod N) →+ G) (hi : Function.Injective label) :
    ∃ grid : Fin N → Equiv.Perm (Fin n → ZMod N), ∀ t : Fin N, ∀ y,
      t.val • Q + label y = exp (((t.val : ℂ) / N) • mark) +
        periodValue (exp.comp period.toLinearMap.toAddMonoidHom) N (grid t y) := by
  classical
  let E := exp.comp period.toLinearMap.toAddMonoidHom
  have he : Function.Surjective E := onto.comp period.surjective
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have step (t : Fin N) (y : Fin n → ZMod N) :
      ∃ v, periodValue E N v = t.val • Q + label y - exp (((t.val : ℂ) / N) • mark) := by
    apply periodMap_surjective E ker N he
    have hy : N • y = 0 := by
      funext j
      rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
    have hm : N • exp (((t.val : ℂ) / N) • mark) = t.val • exp mark := by
      rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_div_cancel₀ _ hn,
        Nat.cast_smul_eq_nsmul, map_nsmul]
    rw [smul_sub, smul_add, smul_comm N t.val, hQ, ← map_nsmul label, hy, map_zero,
      add_zero, hm, sub_self]
  choose g hg using step
  have hinj (t : Fin N) : Function.Injective (g t) := by
    intro x y h
    have hxy := (hg t x).symm.trans ((congrArg (periodValue E N) h).trans (hg t y))
    exact hi (add_left_cancel (sub_left_inj.mp hxy))
  refine ⟨fun t => Equiv.ofBijective (g t) (Finite.injective_iff_bijective.mp (hinj t)), ?_⟩
  intro t y
  exact (sub_eq_iff_eq_add'.mp (hg t y).symm)

end Q484.Readout
