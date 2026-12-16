import Q473Plus.Surface.AdelicRoot

namespace Q473Plus.Surface

variable {p q : ℕ} [Fact p.Prime] {R k : Type*} [CommRing R] [Field k]
  [Finite k] [CharP k p]

include p in
theorem multiplicative_section (f : R →+* k) (sur : Function.Surjective f)
    [IsAdicComplete (RingHom.ker f) R] :
    ∃ t : k →* R, ∀ x, f (t x) = x := by
  let I := RingHom.ker f
  let e : (R ⧸ I) ≃+* k := RingHom.quotientKerEquivOfSurjective sur
  let _ : CharP (R ⧸ I) p := charP_of_injective_ringHom
    (f := e.symm.toRingHom) e.symm.injective p
  let φ : k →* (R ⧸ I) := e.symm.toRingHom.toMonoidHom
  let ψ := Perfection.liftMonoidHom p k (R ⧸ I) φ
  refine ⟨(Perfection.teichmuller p I).comp ψ,?_⟩
  intro x
  change e (Ideal.Quotient.mk I (Perfection.teichmuller p I (ψ x))) = x
  rw [Perfection.mk_teichmuller]
  change e (Perfection.coeffMonoidHom _ p 0 (Perfection.liftMonoidHom p k _ φ x)) = x
  rw [Perfection.coeffMonoidHom_zero_liftMonoidHom]
  exact e.apply_symm_apply x

theorem norm_one_lift [StarRing R] (f : R →+* k) (sur : Function.Surjective f)
    [IsAdicComplete (RingHom.ker f) R] (conj : ∀ z, f (star z) = (f z)^p)
    (hq : 2 ≤ q) {u : k} (hu : orderOf u = 2^q-1) (hn : u^(p+1) = 1) :
    ∃ x : R, f x = u ∧ x * star x = 1 ∧ orderOf x = 2^q-1 ∧ x^(p+1) = 1 := by
  obtain ⟨t,ht⟩ := multiplicative_section (p := p) f sur
  let z := t u
  have zn : z^(p+1) = 1 := by unfold z; rw [← map_pow,hn,map_one]
  have zd : z^(2^q-1) = 1 := by unfold z; rw [← map_pow,← hu,pow_orderOf_eq_one,map_one]
  let w := z * (star z)^p
  have wn : w * star w = 1 := by
    simp only [w,star_mul,star_pow,star_star]
    calc
      _ = z^(p+1) * star (z^(p+1)) := by rw [star_pow,pow_succ,pow_succ]; ring
      _ = 1 := by rw [zn,star_one,mul_one]
  have wp (n : ℕ) (h : z^n = 1) : w^n = 1 := by
    rw [show w = z * (star z)^p from rfl,mul_pow,pow_right_comm (star z),← star_pow,h,
      star_one,one_pow,mul_one]
  have red : f w = u^2 := by
    have nz : u ≠ 0 := by intro h; rw [h,zero_pow (by omega)] at hn; exact zero_ne_one hn
    have fr : (u^p)^p = u := by
      have he : u^p * u = 1 := by rwa [← pow_succ]
      have he' : (u^p)^p * u^p = 1 := by rw [← mul_pow,he,one_pow]
      calc
        _ = (u^p)^p * (u^p * u) := by rw [he,mul_one]
        _ = u := by rw [← mul_assoc,he',one_mul]
    simp only [w,z,map_mul,map_pow,conj,ht,fr,sq]
  let n := 2^(q-1)
  have eq : f (w^n) = u := by
    have e : 2*n = 2^q := by
      unfold n
      rw [mul_comm,← pow_succ,Nat.sub_add_cancel (by omega)]
    have pos : 1 ≤ (2:ℕ)^q := Nat.succ_le_of_lt (by positivity : 0 < (2 : ℕ)^q)
    rw [map_pow,red,← pow_mul,e,← Nat.sub_add_cancel pos, pow_succ,
      ← hu,pow_orderOf_eq_one,one_mul]
  refine ⟨w^n,eq,?_,?_,?_⟩
  · rw [star_pow,← mul_pow,wn,one_pow]
  · apply Nat.dvd_antisymm
    · rw [orderOf_dvd_iff_pow_eq_one,pow_right_comm,wp _ zd,one_pow]
    · rw [← hu,← eq,orderOf_dvd_iff_pow_eq_one,← map_pow,pow_orderOf_eq_one,map_one]
  · rw [pow_right_comm,wp _ zn,one_pow]

end Q473Plus.Surface


