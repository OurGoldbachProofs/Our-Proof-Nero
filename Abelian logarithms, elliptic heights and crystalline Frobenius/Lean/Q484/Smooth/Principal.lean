import Q484.Smooth.IdealNorm
import Q484.Smooth.ExpDen

namespace Q484.Smooth

open scoped NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- Convert the integer denominator used for the sampled couplings to
    an ideal denominator for the entire path expansion (lines 810–815). -/
theorem idealClears_natCast {d : ℕ} {x : K}
    (h : (d : K) * x ∈ (integralClosure ℤ K).toSubring) :
    IdealClears (Ideal.span {(d : 𝓞 K)}) x := by
  intro a ha
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
  let z : 𝓞 K := ⟨(d : K) * x, h⟩
  refine ⟨b * z, ?_⟩
  rw [map_mul, map_natCast, map_mul]
  change (d : K) * algebraMap (𝓞 K) K b * x = algebraMap (𝓞 K) K b * (d * x)
  ac_rfl

theorem natCast_span_ne_bot {d : ℕ} (hd : 0 < d) :
    Ideal.span {(d : 𝓞 K)} ≠ ⊥ :=
  mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hd.ne')

theorem normalizedLogNorm_natCast (d : ℕ) :
    normalizedLogNorm (Ideal.span {(d : 𝓞 K)}) = Real.log (d : ℝ) := by
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have h : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [normalizedLogNorm, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank,
    Nat.cast_pow, Real.log_pow, mul_comm, mul_div_cancel_right₀ _ h]

theorem idealClears_fourier {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U A V : Matrix ι ι K) (D c T : ℕ)
    (hu : ∀ i j, U i j ∈ (integralClosure ℤ K).toSubring)
    (ha : ∀ i j, (c : K) * A i j ∈ (integralClosure ℤ K).toSubring)
    (hv : ∀ i j, (D : K) * V i j ∈ (integralClosure ℤ K).toSubring) (i j : ι) :
    IdealClears (Ideal.span {((D * c ^ T * T.factorial : ℕ) : 𝓞 K)})
      ((U * expDen_trunc A T * V) i j) := by
  apply idealClears_natCast
  simpa only [Nat.cast_mul, Nat.cast_pow] using
    expDen_fourier (integralClosure ℤ K).toSubring U A V D c T hu ha hv i j

end Q484.Smooth
