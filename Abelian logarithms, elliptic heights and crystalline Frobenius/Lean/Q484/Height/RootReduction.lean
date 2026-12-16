import Q484.Height.RootTower
import Q484.Height.BettiRoots
import Q484.Height.ColumnReduction

namespace Q484.Height

variable (L : Type) [Field L] [IsAlgClosed L] [Algebra L ℂ] (N : ℕ) (hn : N ≠ 0)

theorem canonicalRoot_reduce (p : ℕ) (hp : p ≠ 0) (h : p ∣ N) :
    canonicalRoot L N hn ^ (N / p) = canonicalRoot L p hp := by
  apply Units.ext
  apply (algebraMap L ℂ).injective
  rw [Units.val_pow_eq_pow_val, map_pow, canonicalRoot_spec, canonicalRoot_spec,
    ← Complex.exp_nat_mul]
  congr 1
  have hm : (p : ℂ) * ((N / p : ℕ) : ℂ) = N := by exact_mod_cast Nat.mul_div_cancel' h
  have hn' : (N : ℂ) ≠ 0 := by exact_mod_cast hn
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  rw [← mul_div_assoc, div_eq_div_iff hn' hp', ← hm]
  ring

private noncomputable def rootGen : killedBy N (Additive Lˣ) :=
  ⟨Additive.ofMul (canonicalRoot L N hn), (canonicalRoot_primitive L N hn).pow_eq_one⟩

include hn in
private theorem rootGen_surj (z : killedBy N (Additive Lˣ)) :
    ∃ m : ℕ, m • rootGen L N hn = z := by
  let _ : NeZero N := ⟨hn⟩
  have hr : IsPrimitiveRoot (canonicalRoot L N hn : L) N := by
    apply IsPrimitiveRoot.of_map_of_injective (f := algebraMap L ℂ) _
      (algebraMap L ℂ).injective
    rw [canonicalRoot_spec]
    exact Complex.isPrimitiveRoot_exp N hn
  have he : (z.val.toMul : L) ^ N = 1 := by
    rw [← Units.val_pow_eq_pow_val, show z.val.toMul ^ N = 1 from z.property, Units.val_one]
  obtain ⟨m, _, hm'⟩ := hr.eq_pow_of_pow_eq_one he
  have hm : canonicalRoot L N hn ^ m = z.val.toMul := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, hm']
  exact ⟨m, Subtype.ext (congrArg Additive.ofMul hm)⟩

private noncomputable def rawRootCoord : killedBy N (Additive Lˣ) ≃+ ZMod N := by
  letI : NeZero N := ⟨hn⟩
  refine (killedUnitsRoots N L).trans ?_
  have hr := canonicalRoot_primitive L N hn
  rw [← hr.zpowers_eq]
  exact hr.zmodEquivZPowers.symm

include hn in
private theorem normalizedRoot_exists :
    ∃ b : killedBy N (Additive Lˣ) ≃+ ZMod N, b (rootGen L N hn) = 1 := by
  let b := rawRootCoord L N hn
  let u := b (rootGen L N hn)
  obtain ⟨m, hm⟩ := rootGen_surj L N hn (b.symm 1)
  have hu : (m : ZMod N) * u = 1 := by
    rw [← nsmul_eq_mul, show u = b (rootGen L N hn) from rfl, ← map_nsmul, hm,
      b.apply_symm_apply]
  refine ⟨{ toFun := fun z => m • b z
            invFun := fun x => b.symm (u * x)
            left_inv := ?_
            right_inv := ?_
            map_add' := ?_ }, ?_⟩
  · intro z
    change b.symm (u * (m • b z)) = z
    rw [nsmul_eq_mul, ← mul_assoc, mul_comm u, hu, one_mul, b.symm_apply_apply]
  · intro x
    change m • b (b.symm (u * x)) = x
    rw [b.apply_symm_apply, nsmul_eq_mul, ← mul_assoc, hu, one_mul]
  · intro x y
    rw [map_add, smul_add]
  · exact (nsmul_eq_mul m u).trans hu

noncomputable def canonicalBettiRoot : killedBy N (Additive Lˣ) ≃+ ZMod N :=
  (normalizedRoot_exists L N hn).choose

theorem canonicalBettiRoot_pow (z : killedBy N (Additive Lˣ)) (m : ℕ)
    (hz : z.val.toMul = canonicalRoot L N hn ^ m) :
    canonicalBettiRoot L N hn z = (m : ZMod N) := by
  have he : z = m • rootGen L N hn := Subtype.ext (congrArg Additive.ofMul hz)
  have h1 : canonicalBettiRoot L N hn (rootGen L N hn) = 1 :=
    (normalizedRoot_exists L N hn).choose_spec
  rw [he, map_nsmul, h1, nsmul_eq_mul, mul_one]

theorem canonicalBettiRoot_reduce (p : ℕ) (hp : p ≠ 0) (h : p ∣ N)
    (z : killedBy N (Additive Lˣ)) :
    canonicalBettiRoot L p hp (columnTorsion h (AddMonoidHom.id _) z) =
      ZMod.castHom h (ZMod p) (canonicalBettiRoot L N hn z) := by
  obtain ⟨m, he⟩ := rootGen_surj L N hn z
  have hm : canonicalRoot L N hn ^ m = z.val.toMul :=
    congrArg (fun t : killedBy N (Additive Lˣ) => t.val.toMul) he
  rw [canonicalBettiRoot_pow L N hn z m hm.symm, map_natCast]
  apply canonicalBettiRoot_pow
  change z.val.toMul ^ (N / p) = _
  rw [← hm, ← canonicalRoot_reduce L N hn p hp h, ← pow_mul, ← pow_mul, mul_comm m]

theorem canonicalBettiRoot_prime [Fact N.Prime] :
    canonicalBettiRoot L N hn =
      bettiRoot N (canonicalRoot L N hn) (canonicalRoot_primitive L N hn) := by
  ext z
  obtain ⟨m, he⟩ := rootGen_surj L N hn z
  have hm : canonicalRoot L N hn ^ m = z.val.toMul :=
    congrArg (fun t : killedBy N (Additive Lˣ) => t.val.toMul) he
  rw [canonicalBettiRoot_pow L N hn z m hm.symm,
    bettiRoot_zpow N _ _ z (m : ℤ) (by rw [zpow_natCast, hm]), Int.cast_natCast]

end Q484.Height
