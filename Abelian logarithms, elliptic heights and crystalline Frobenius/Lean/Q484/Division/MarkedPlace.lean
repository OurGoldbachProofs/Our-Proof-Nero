import Q484.Division.IntegralNorm

namespace Q484.Division

open NumberField IsDedekindDomain

variable {F C : Type*} [Field F] [NumberField F] [NormedField C]
  [IsUltrametricDist C] (φ : F →+* C)

/-- The prime selected by the given embedding at the marked place. -/
def markedPlace : Ideal (𝓞 F) where
  carrier := {a | ‖φ (algebraMap (𝓞 F) F a)‖ < 1}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change ‖φ (algebraMap (𝓞 F) F (a + b))‖ < 1
    rw [map_add, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  smul_mem' := by
    intro a b hb
    change ‖φ (algebraMap (𝓞 F) F (a * b))‖ < 1
    rw [map_mul, map_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (integral_norm_le_one φ a)).trans_lt hb

theorem mem_markedPlace (a : 𝓞 F) :
    a ∈ markedPlace φ ↔ ‖φ (algebraMap (𝓞 F) F a)‖ < 1 := Iff.rfl

theorem markedPlace_isPrime : (markedPlace φ).IsPrime := by
  constructor
  · intro h
    have h1 : (1 : 𝓞 F) ∈ markedPlace φ := by rw [h]; exact Submodule.mem_top
    simpa [mem_markedPlace] using h1
  · intro a b h
    rw [mem_markedPlace, map_mul, map_mul, norm_mul] at h
    rw [mem_markedPlace, mem_markedPlace]
    by_contra! hn
    exact h.not_ge (one_le_mul_of_one_le_of_one_le hn.1 hn.2)

variable {p : ℕ} (hp : p.Prime) (hn : ‖(p : C)‖ = (p : ℝ)⁻¹)

include hp hn

theorem natCast_mem_markedPlace : (p : 𝓞 F) ∈ markedPlace φ := by
  rw [mem_markedPlace, map_natCast, map_natCast, hn]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

theorem markedPlace_ne_bot : markedPlace φ ≠ ⊥ := by
  intro h
  have hm := natCast_mem_markedPlace φ hp hn
  rw [h, Ideal.mem_bot] at hm
  exact (Nat.cast_ne_zero.mpr hp.ne_zero) hm

theorem markedPlace_isMaximal : (markedPlace φ).IsMaximal := by
  let v : HeightOneSpectrum (𝓞 F) :=
    ⟨markedPlace φ, markedPlace_isPrime φ, markedPlace_ne_bot φ hp hn⟩
  exact v.isMaximal

theorem markedPlace_liesOver : (markedPlace φ).LiesOver (Ideal.span {(p : ℤ)}) := by
  let v : HeightOneSpectrum ℤ :=
    ⟨Ideal.span {(p : ℤ)}, (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp), by simp [hp.ne_zero]⟩
  letI := markedPlace_isPrime φ
  rw [Ideal.liesOver_iff, Ideal.under_def]
  apply v.isMaximal.eq_of_le
    (Ideal.IsPrime.comap (algebraMap ℤ (𝓞 F)) (K := markedPlace φ)).ne_top
  change Ideal.span {(p : ℤ)} ≤ _
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
  exact natCast_mem_markedPlace φ hp hn

end Q484.Division
