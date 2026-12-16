import Q473Plus.TateFunctor

namespace Q473Plus

variable {p : ℕ} [Fact p.Prime] {N M : Type*}

theorem integral_additive_linear (f : (N → ℤ_[p]) →+ (M → ℤ_[p])) (c : ℤ_[p])
    (x : N → ℤ_[p]) : f (c • x) = c • f x := by
  funext i
  apply Q473.PrimeBridge.padic_ext_positive
  intro n hn
  let m := (PadicInt.toZModPow n c).val
  have hm : PadicInt.toZModPow n (m : ℤ_[p]) = PadicInt.toZModPow n c := by
    rw [map_natCast]
    exact ZMod.natCast_zmod_val _
  have hd : (p : ℤ_[p])^n ∣ c - m := by
    rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,hm,sub_self]
  obtain ⟨a,ha⟩ := hd
  have eq : c • x - m • x = p^n • (a • x) := by
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p] m,← sub_smul,ha,mul_smul,
      ← Nat.cast_pow,Nat.cast_smul_eq_nsmul]
  have h := congrArg f eq
  rw [map_sub,map_nsmul,map_nsmul] at h
  have h' := congrFun h i
  simp only [Pi.sub_apply,Pi.smul_apply] at h'
  simp only [nsmul_eq_mul] at h'
  rw [Pi.smul_apply,smul_eq_mul,map_mul,← hm,← map_mul,← sub_eq_zero,← map_sub,← RingHom.mem_ker,
    PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
  rw [h',Nat.cast_pow]
  exact dvd_mul_right _ _

end Q473Plus


