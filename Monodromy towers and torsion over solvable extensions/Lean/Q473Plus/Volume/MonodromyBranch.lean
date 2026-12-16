import Q473Plus.Volume.ToricAtlas

namespace Q473Plus.Volume.Cartier

variable {r : ℕ} {S : Type} (ρ : Multiplicative (Fin r → ℤ) →* Equiv.Perm S)
    (x : S) (v : Fin r → ℤ)

def sheetLattice : AddSubgroup (Fin r → ℤ) where
  carrier := {w | ρ (Multiplicative.ofAdd w) x = x}
  zero_mem' := by simp
  add_mem' := by
    intro u w hu hw
    change ρ (Multiplicative.ofAdd u * Multiplicative.ofAdd w) x = x
    change ρ (Multiplicative.ofAdd w) x = x at hw
    rw [map_mul, Equiv.Perm.mul_apply, hw]
    exact hu
  neg_mem' := by
    intro w hw
    change ρ (Multiplicative.ofAdd w)⁻¹ x = x
    change ρ (Multiplicative.ofAdd w) x = x at hw
    rw [map_inv]
    apply (ρ (Multiplicative.ofAdd w)).injective
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, hw]
    rfl

theorem sheet_period :
    Function.minimalPeriod (ρ (Multiplicative.ofAdd v)) x =
      addOrderOf (v : (Fin r → ℤ) ⧸ sheetLattice ρ x) := by
  rw [← ray_translation_period (sheetLattice ρ x) v 0,
    Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  rw [ray_translation_return]
  change (ρ (Multiplicative.ofAdd v))^[n] x = x ↔
    ρ (Multiplicative.ofAdd v ^ n) x = x
  rw [map_pow, Equiv.Perm.coe_pow]

variable [Finite S]

theorem sheet_period_pos :
    0 < Function.minimalPeriod (ρ (Multiplicative.ofAdd v)) x := by
  let σ := ρ (Multiplicative.ofAdd v)
  have hp : Function.IsPeriodicPt σ (orderOf σ) x := by
    change σ^[orderOf σ] x = x
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
    rfl
  exact Nat.pos_of_dvd_of_pos (Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hp)
    (orderOf_pos σ)

noncomputable def monodromyRay {G : Type} [Group G] (T : G)
    (length : ℚ) (hl : 0 ≤ length) : Ray where
  length := length
  e := Function.minimalPeriod (ρ (Multiplicative.ofAdd v)) x
  order := max 1 (orderOf T)
  finiteRay := orderOf T ≠ 0
  length_nonneg := hl
  index_pos := by exact_mod_cast Nat.succ_le_of_lt (sheet_period_pos ρ x v)
  order_pos := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

noncomputable def monodromyBranch {G ι : Type} [Group G] (T : G)
    (length : ℚ) (hl : 0 ≤ length) (ε : ℚ) (label : ε * length < 1 → ι) :
    BranchData (monodromyRay ρ x v T length hl) ε ι where
  rank := r
  L := sheetLattice ρ x
  v := v
  s := orderOf T
  label := label
  he := congrArg Nat.cast (sheet_period ρ x v)
  hf := Iff.rfl
  ho := by
    intro h
    change orderOf T ≠ 0 at h
    change max 1 (orderOf T : ℚ) = (orderOf T : ℚ)
    exact max_eq_right (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

end Q473Plus.Volume.Cartier
