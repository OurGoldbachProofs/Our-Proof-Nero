import Q484.Mixed.RadicalUnit

open scoped NumberField

namespace Q484.JointCrystal

private theorem power_difference_factor
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x y : R) (he : f x = f y) (n : ℕ) :
    ∃ b : R, x ^ n - y ^ n = (x - y) * b ∧
      f b * f y = (n : S) * f y ^ n := by
  induction n with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨b, hb, hf⟩ := ih
    refine ⟨b * x + y ^ n, ?_, ?_⟩
    · rw [pow_succ, pow_succ, mul_add, ← mul_assoc, ← hb]
      ring
    · rw [map_add, map_mul, map_pow, he, hf, Nat.cast_succ, pow_succ]
      ring

private theorem equal_radicals {F : Type} [Field F] [NumberField F]
    (w : Ideal (𝓞 F)) [w.IsMaximal] (x z : 𝓞 F) (N : ℕ)
    (hN : (N : 𝓞 F) ∉ w) (hz : z ∉ w) (hpow : x ^ N = z ^ N)
    (he : Ideal.Quotient.mk w x = Ideal.Quotient.mk w z) : x = z := by
  let f := Ideal.Quotient.mk w
  have hz' : f z ≠ 0 := fun h => hz (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hN' : (N : (𝓞 F) ⧸ w) ≠ 0 := by
    rw [← map_natCast f]
    exact fun h => hN (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨b, hb, hf⟩ := power_difference_factor f x z he N
  have hne : b ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul] at hf
    exact mul_ne_zero hN' (pow_ne_zero N hz') hf.symm
  have hzero : (x - z) * b = 0 := by rw [← hb, hpow, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hne)



open NumberField

def localPowerUnit {F : Type} [Field F] [NumberField F] (w : Ideal (𝓞 F)) (a : F) : Prop :=
  ∃ b c : 𝓞 F, b ∉ w ∧ c ∉ w ∧ a = (b : F) / (c : F)

theorem radical_local_unit {F : Type} [Field F] [NumberField F]
    (w : Ideal (𝓞 F)) [w.IsMaximal] {N : ℕ} (hn : 0 < N)
    {y : F} (hy : localPowerUnit w (y ^ N)) : localPowerUnit w y := by
  obtain ⟨b,c,hb,hc,h⟩ := hy
  have hc0 : c ≠ 0 := fun he => hc (he ▸ w.zero_mem)
  obtain ⟨z,hz,hp⟩ := Q484.Mixed.radical_unit (K := F) (F := F) c b y N hn (by simpa using h) hc0
  have hc' : (c : F) ≠ 0 := fun he => hc0 (RingOfIntegers.ext he)
  refine ⟨z,c,?_,hc,?_⟩
  · intro hzw
    have hh : z ^ N ∈ w := by
      rw [← Nat.sub_add_cancel hn, pow_succ]
      exact w.mul_mem_left _ hzw
    have hp' : z ^ N = c ^ (N - 1) * b := by
      apply RingOfIntegers.ext
      change (z : F) ^ N = (c : F) ^ (N - 1) * (b : F)
      have hz' : (z : F) = (c : F) * y := by simpa using hz
      rw [hz',mul_pow,h,← mul_div_assoc,div_eq_iff hc']
      calc
        _ = (c : F) ^ (N-1+1) * (b : F) := by rw [Nat.sub_add_cancel hn]
        _ = _ := by rw [pow_succ]; ring
    rw [hp'] at hh
    have hm : c ^ (N-1) * b ∈ w := hh
    exact (w.primeCompl.mul_mem (w.primeCompl.pow_mem (show c ∈ w.primeCompl from hc) _)
      (show b ∈ w.primeCompl from hb) : c ^ (N-1) * b ∉ w) hm
  · rw [eq_div_iff hc',mul_comm]
    simpa using hz.symm

theorem localPowerUnit_ne_zero {F : Type} [Field F] [NumberField F]
    {w : Ideal (𝓞 F)} {y : F} (hy : localPowerUnit w y) : y ≠ 0 := by
  obtain ⟨b,c,hb,hc,rfl⟩ := hy
  exact div_ne_zero (fun h => hb ((show b = 0 from RingOfIntegers.ext h) ▸ w.zero_mem))
    (fun h => hc ((show c = 0 from RingOfIntegers.ext h) ▸ w.zero_mem))

theorem inertia_local_radical {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] (w : Ideal (𝓞 F)) [w.IsMaximal] (σ : F ≃ₐ[K] F)
    (hin : ∀ x : 𝓞 F, σ • x - x ∈ w) (y : F) (N : ℕ) (hn : 0 < N)
    (hN : (N : 𝓞 F) ∉ w) (hu : localPowerUnit w (y ^ N)) (hp : σ y ^ N = y ^ N) :
    σ y = y := by
  obtain ⟨b,c,hb,hc,rfl⟩ := radical_local_unit w hn hu
  have hc' : (c : F) ≠ 0 := fun he => hc ((show c = 0 from RingOfIntegers.ext he) ▸ w.zero_mem)
  have hcσ := (map_ne_zero_iff σ σ.injective).mpr hc'
  rw [map_div₀,div_pow,div_pow,div_eq_div_iff (pow_ne_zero N hcσ) (pow_ne_zero N hc')] at hp
  have red (x : 𝓞 F) : Ideal.Quotient.mk w (σ • x) = Ideal.Quotient.mk w x := by
    rw [← sub_eq_zero,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hin x)
  have hσc : σ • c ∉ w := fun he => hc (Ideal.Quotient.eq_zero_iff_mem.mp
    ((red c).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr he)))
  have h : (σ • b) * c = b * (σ • c) := by
    apply equal_radicals w _ _ N hN (w.primeCompl.mul_mem hb hσc)
    · rw [mul_pow,mul_pow]
      apply RingOfIntegers.ext
      exact hp
    · rw [map_mul,map_mul,red,red]
  rw [map_div₀,div_eq_div_iff hcσ hc']
  exact congrArg (fun z : 𝓞 F => (z : F)) h

end Q484.JointCrystal
