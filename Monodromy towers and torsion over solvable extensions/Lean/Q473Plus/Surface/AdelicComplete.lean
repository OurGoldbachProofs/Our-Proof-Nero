import Mathlib

namespace Q473Plus.Surface
open QuadraticAlgebra IsLocalRing

variable {p : ℕ} [Fact p.Prime] (D : ℤ_[p])

abbrev quadOrder := QuadraticAlgebra ℤ_[p] D 0
abbrev quadResidue := QuadraticAlgebra (ZMod p) (PadicInt.toZMod D) 0

noncomputable def quadReduce : quadOrder D →+* quadResidue D where
  toFun x := ⟨PadicInt.toZMod x.re,PadicInt.toZMod x.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

theorem quadSurj : Function.Surjective (quadReduce D) := by
  intro x
  obtain ⟨a,ha⟩ := ZMod.ringHom_surjective PadicInt.toZMod x.re
  obtain ⟨b,hb⟩ := ZMod.ringHom_surjective PadicInt.toZMod x.im
  exact ⟨⟨a,b⟩,QuadraticAlgebra.ext ha hb⟩

theorem quadDvd (n : ℕ) (x : quadOrder D) :
    (p : quadOrder D)^n ∣ x ↔ (p : ℤ_[p])^n ∣ x.re ∧ (p : ℤ_[p])^n ∣ x.im := by
  rw [← Nat.cast_pow,← Nat.cast_pow]
  constructor
  · rintro ⟨y,rfl⟩
    simp only [re_mul,im_mul,re_natCast,im_natCast,mul_zero,zero_mul,add_zero,dvd_mul_right,and_self]
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    refine ⟨⟨a,b⟩,?_⟩
    apply QuadraticAlgebra.ext <;> simp only [ha,hb,re_mul,im_mul,re_natCast,im_natCast,mul_zero,zero_mul,add_zero]

theorem quadKer : RingHom.ker (quadReduce D) = Ideal.span {(p : quadOrder D)} := by
  ext x
  have h := quadDvd D 1 x
  simp only [pow_one] at h
  rw [RingHom.mem_ker,Ideal.mem_span_singleton,h,QuadraticAlgebra.ext_iff]
  change (PadicInt.toZMod x.re = 0 ∧ PadicInt.toZMod x.im = 0) ↔ _
  simp only [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

theorem quadComplete : IsAdicComplete (RingHom.ker (quadReduce D)) (quadOrder D) := by
  have pre (x : ℕ → ℤ_[p]) (h : ∀ {m n}, m ≤ n → (p : ℤ_[p])^m ∣ x m - x n) :
      ∃ y, ∀ n, (p : ℤ_[p])^n ∣ x n - y := by
    have ht := IsPrecomplete.prec' (I := maximalIdeal ℤ_[p]) x
    simp only [← Ideal.one_eq_top,smul_eq_mul,mul_one,SModEq.sub_mem,
      PadicInt.maximalIdeal_eq_span_p,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at ht
    exact ht h
  have sep (x : ℤ_[p]) (h : ∀ n : ℕ, (p : ℤ_[p])^n ∣ x) : x = 0 := by
    have ht := IsHausdorff.haus' (I := maximalIdeal ℤ_[p]) x
    simp only [← Ideal.one_eq_top,smul_eq_mul,mul_one,SModEq.sub_mem,sub_zero,
      PadicInt.maximalIdeal_eq_span_p,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at ht
    exact ht h
  rw [quadKer]
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    simp only [← Ideal.one_eq_top,smul_eq_mul,mul_one,SModEq.sub_mem,sub_zero,
      Ideal.span_singleton_pow,Ideal.mem_span_singleton,quadDvd] at hx
    exact QuadraticAlgebra.ext (sep _ fun n => (hx n).1) (sep _ fun n => (hx n).2)
  · intro x hx
    simp only [← Ideal.one_eq_top,smul_eq_mul,mul_one,SModEq.sub_mem,
      Ideal.span_singleton_pow,Ideal.mem_span_singleton,quadDvd,re_sub,im_sub] at hx ⊢
    obtain ⟨a,ha⟩ := pre (fun i => (x i).re) fun h => (hx h).1
    obtain ⟨b,hb⟩ := pre (fun i => (x i).im) fun h => (hx h).2
    exact ⟨⟨a,b⟩,fun n => ⟨ha n,hb n⟩⟩

end Q473Plus.Surface

