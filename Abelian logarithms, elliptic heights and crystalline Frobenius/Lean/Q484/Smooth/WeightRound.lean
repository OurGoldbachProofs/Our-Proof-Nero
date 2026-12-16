import Q484.Smooth.RoundIdeal

namespace Q484.Smooth
open scoped NumberField ComplexConjugate

variable {K : Type*} [Field K] [NumberField K]

theorem gaussianWeight_norm (σ τ : K →+* ℂ) (i : K) (hi : σ i = Complex.I)
    (bits : ℕ) (x : K) (a b : ℤ)
    (hx : (2 : K)^bits * x = (a : K) + (b : K) * i) : ‖τ x‖ = ‖σ x‖ := by
  have hs : i ^ 2 = -1 := by
    apply σ.injective
    rw [map_pow, hi, Complex.I_sq, map_neg, map_one]
  have ht : τ i ^ 2 = Complex.I ^ 2 := by
    rw [← map_pow, hs, map_neg, map_one, Complex.I_sq]
  have hσ := congrArg σ hx
  have hτ := congrArg τ hx
  simp only [map_mul, map_add, map_pow, map_intCast, map_ofNat, hi] at hσ hτ
  apply mul_left_cancel₀ (show ‖(2 : ℂ)^bits‖ ≠ 0 from norm_ne_zero_iff.mpr
    (pow_ne_zero _ two_ne_zero))
  rw [← norm_mul, ← norm_mul, hτ, hσ]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ ht with h | h
  · rw [h]
  · rw [h]
    have he := Complex.norm_conj ((a : ℂ) + (b : ℂ) * Complex.I)
    simpa only [map_add, map_mul, map_intCast, Complex.conj_I] using he

theorem gaussianDyadicRoundBounded {S T : Type*} {M : ℝ} (σ : K →+* ℂ) (i : K)
    (hi : σ i = Complex.I) (bits : ℕ) (w : S → T → ℂ)
    (hw : ∀ s t, ‖w s t‖ ≤ M) :
    ∃ v : S → T → K, ∀ s t,
      IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (v s t) ∧
      ‖σ (v s t) - w s t‖ ≤ 2 / (2 : ℝ)^bits ∧
      ∀ τ : K →+* ℂ, ‖τ (v s t)‖ ≤ M + 2 / (2 : ℝ)^bits := by
  obtain ⟨v, a, b, hv⟩ := gaussianDyadicRoundFamily σ i hi bits
    (fun p : S × T => w p.1 p.2)
  refine ⟨fun s t => v (s,t), ?_⟩
  intro s t
  obtain ⟨hx, he⟩ := hv (s,t)
  refine ⟨idealClears_natCast ?_, ?_, ?_⟩
  · rw [Nat.cast_pow, Nat.cast_ofNat, hx]
    let O := (integralClosure ℤ K).toSubring
    have hz (n : ℤ) : (n : K) ∈ O := by
      have h : n • (1 : K) ∈ O := O.toAddSubgroup.zsmul_mem O.one_mem n
      rwa [zsmul_eq_mul, mul_one] at h
    exact O.add_mem (hz _) (O.mul_mem (hz _) (gaussianUnit_integral σ i hi))
  · rw [norm_sub_rev]
    exact he
  · intro τ
    rw [gaussianWeight_norm σ τ i hi bits _ _ _ hx]
    calc
      _ = ‖w s t - (w s t - σ (v (s,t)))‖ := by rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (hw s t) he)

theorem gaussianDyadicRoundWeights {S T : Type*} (σ : K →+* ℂ) (i : K)
    (hi : σ i = Complex.I) (bits : ℕ) (w : S → T → ℂ)
    (hw : ∀ s t, ‖w s t‖ ≤ 1) :
    ∃ v : S → T → K, ∀ s t,
      IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (v s t) ∧
      ‖σ (v s t) - w s t‖ ≤ 2 / (2 : ℝ)^bits ∧
      ∀ τ : K →+* ℂ, ‖τ (v s t)‖ ≤ 1 + 2 / (2 : ℝ)^bits :=
  gaussianDyadicRoundBounded (M := 1) σ i hi bits w hw

end Q484.Smooth
