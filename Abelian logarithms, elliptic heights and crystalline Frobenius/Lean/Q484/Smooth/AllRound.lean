import Q484.Smooth.WeightRound

namespace Q484.Smooth

open scoped NumberField

variable {K : Type*} [Field K] [NumberField K]
variable {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]

private lemma allRoundScalarProduct {a b c d : ℂ} {ε M N : ℝ}
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ N) (hc : ‖a - c‖ ≤ ε) (hd : ‖b - d‖ ≤ ε) :
    ‖a * b - c * d‖ ≤ M * ε + ε * (N + ε) := by
  have he := (norm_nonneg _).trans hc
  have h : ‖d‖ ≤ N + ε := by
    calc
      ‖d‖ = ‖b - (b - d)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hb hd)
  rw [show a * b - c * d = a * (b - d) + (a - c) * d by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul ha hd (norm_nonneg _) ((norm_nonneg _).trans ha))
    (mul_le_mul hc h (norm_nonneg _) he)

/-- Rounding the two low rank factors simultaneously, lines 533–537. -/
theorem gaussianDyadicRoundMatrixAll (σ : K →+* ℂ) (i : K) (hi : σ i = Complex.I)
    (bits : ℕ) (A : Matrix m r ℂ) (B : Matrix r n ℂ) {M N : ℝ}
    (ha : ∀ j k, ‖A j k‖ ≤ M) (hb : ∀ k l, ‖B k l‖ ≤ N) :
    ∃ (L : Matrix m r K) (R : Matrix r n K) (D : Ideal (𝓞 K)),
      D = Ideal.span {(↑((2 : ℕ) ^ bits) : 𝓞 K)} ∧ D ≠ ⊥ ∧
      normalizedLogNorm D = (bits : ℝ) * Real.log 2 ∧
      (∀ j k, IdealClears D (L j k) ∧ ‖A j k - σ (L j k)‖ ≤ 2 / (2 : ℝ)^bits ∧
        ∀ τ : K →+* ℂ, ‖τ (L j k)‖ ≤ M + 2 / (2 : ℝ)^bits) ∧
      (∀ k l, IdealClears D (R k l) ∧ ‖B k l - σ (R k l)‖ ≤ 2 / (2 : ℝ)^bits ∧
        ∀ τ : K →+* ℂ, ‖τ (R k l)‖ ≤ N + 2 / (2 : ℝ)^bits) ∧
      (∀ τ : K →+* ℂ, ((L * R).map τ).rank ≤ Fintype.card r) ∧
      (∀ j l, ‖(A * B) j l - σ ((L * R) j l)‖ ≤
        (Fintype.card r : ℝ) * (M * (2 / (2 : ℝ)^bits) +
          (2 / (2 : ℝ)^bits) * (N + 2 / (2 : ℝ)^bits))) ∧
      (∀ (τ : K →+* ℂ) j l, ‖τ ((L * R) j l)‖ ≤
        (Fintype.card r : ℝ) * (M + 2 / (2 : ℝ)^bits) * (N + 2 / (2 : ℝ)^bits)) := by
  obtain ⟨u, hu⟩ := gaussianDyadicRoundBounded σ i hi bits (fun j k => A j k) ha
  obtain ⟨v, hv⟩ := gaussianDyadicRoundBounded σ i hi bits (fun k l => B k l) hb
  let L : Matrix m r K := Matrix.of u
  let R : Matrix r n K := Matrix.of v
  refine ⟨L, R, Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}, rfl,
    natCast_span_ne_bot (by positivity), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [normalizedLogNorm_natCast, Nat.cast_pow, Real.log_pow]
    norm_num
  · intro j k
    refine ⟨(hu j k).1, ?_, (hu j k).2.2⟩
    rw [norm_sub_rev]
    exact (hu j k).2.1
  · intro k l
    refine ⟨(hv k l).1, ?_, (hv k l).2.2⟩
    rw [norm_sub_rev]
    exact (hv k l).2.1
  · intro τ
    have h : (L * R).map τ = L.map τ * R.map τ := by
      ext j l
      simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
    rw [h]
    exact (Matrix.rank_mul_le_left _ _).trans (L.map τ).rank_le_card_width
  · intro j l
    rw [Matrix.mul_apply, Matrix.mul_apply, map_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    let ε := 2 / (2 : ℝ)^bits
    calc
      _ ≤ ∑ _k : r, (M * ε + ε * (N + ε)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [map_mul]
        apply allRoundScalarProduct (ha j k) (hb k l)
        · rw [norm_sub_rev]
          exact (hu j k).2.1
        · rw [norm_sub_rev]
          exact (hv k l).2.1
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ε]
  · intro τ j l
    rw [Matrix.mul_apply, map_sum]
    refine (norm_sum_le _ _).trans ?_
    let ε := 2 / (2 : ℝ)^bits
    calc
      _ ≤ ∑ _k : r, (M + ε) * (N + ε) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [map_mul, norm_mul]
        exact mul_le_mul ((hu j k).2.2 τ) ((hv k l).2.2 τ) (norm_nonneg _)
          ((norm_nonneg _).trans ((hu j k).2.2 τ))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end Q484.Smooth
