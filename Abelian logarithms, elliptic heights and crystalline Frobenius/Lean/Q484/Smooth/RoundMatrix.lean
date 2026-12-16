import Q484.Smooth.RoundIdeal

namespace Q484.Smooth

open scoped NumberField

variable {K : Type*} [Field K] [NumberField K]
variable {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]

private lemma roundScalarProduct {a b c d : ℂ} {ε M N : ℝ}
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
theorem gaussianDyadicRoundMatrix (σ : K →+* ℂ) (i : K) (hi : σ i = Complex.I)
    (bits : ℕ) (A : Matrix m r ℂ) (B : Matrix r n ℂ) {M N : ℝ}
    (ha : ∀ j k, ‖A j k‖ ≤ M) (hb : ∀ k l, ‖B k l‖ ≤ N) :
    ∃ (L : Matrix m r K) (R : Matrix r n K) (D : Ideal (𝓞 K)),
      D = Ideal.span {(↑((2 : ℕ) ^ bits) : 𝓞 K)} ∧ D ≠ ⊥ ∧
      normalizedLogNorm D = (bits : ℝ) * Real.log 2 ∧
      (∀ j k, IdealClears D (L j k) ∧ ‖A j k - σ (L j k)‖ ≤ 2 / (2 : ℝ)^bits) ∧
      (∀ k l, IdealClears D (R k l) ∧ ‖B k l - σ (R k l)‖ ≤ 2 / (2 : ℝ)^bits) ∧
      (∀ τ : K →+* ℂ, ((L * R).map τ).rank ≤ Fintype.card r) ∧
      (∀ j l, ‖(A * B) j l - σ ((L * R) j l)‖ ≤
        (Fintype.card r : ℝ) * (M * (2 / (2 : ℝ)^bits) +
          (2 / (2 : ℝ)^bits) * (N + 2 / (2 : ℝ)^bits))) := by
  let z : (m × r) ⊕ (r × n) → ℂ :=
    Sum.elim (fun p => A p.1 p.2) (fun p => B p.1 p.2)
  obtain ⟨w, D, hD, hne, hn, hw⟩ := gaussianDyadicRoundIdeal σ i hi bits z
  let L : Matrix m r K := Matrix.of fun j k => w (.inl (j, k))
  let R : Matrix r n K := Matrix.of fun k l => w (.inr (k, l))
  refine ⟨L, R, D, hD, hne, hn, fun j k => hw (.inl (j, k)),
    fun k l => hw (.inr (k, l)), ?_, ?_⟩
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
        exact roundScalarProduct (ha j k) (hb k l) (hw (.inl (j, k))).2
          (hw (.inr (k, l))).2
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ε]

end Q484.Smooth

