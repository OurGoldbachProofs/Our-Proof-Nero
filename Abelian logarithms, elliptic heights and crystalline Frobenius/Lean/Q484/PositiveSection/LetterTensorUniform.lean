import Q484.MovingCompare.WordSize

namespace Q484.PositiveSection
open Q484.MovingCompare Q484.Smooth
open scoped NumberField

theorem letterTensorUniform {S X K : Type} [Fintype S] [Nonempty S]
    [Fintype X] [DecidableEq X] [Field K] [NumberField K]
    (Z : S → Matrix X X K) {k : ℕ} (hk : 0 < k) {W : ℝ}
    (words : ∀ {n' l' : ℕ} (x : ℝ) (digits : Fin (n'*l') × Bool → ℤ → List S),
      (∀ t y, (digits t y).length ≤ k * (3 * 2^k)) →
      Nonempty (WordSize (n := n') (l := l') x Z digits W ((2 : ℝ)^W))) :
    ∃ J : Ideal (𝓞 K), ∃ size : ℝ, J ≠ ⊥ ∧ 0 ≤ size ∧
      (∀ s i j, IdealClears J (Z s i j)) ∧
      (∀ s (σ : K →+* ℂ) i j, ‖σ (Z s i j)‖ ≤ size) ∧
      ((Fintype.card X : ℝ) * size + 1)^(k * (3 * 2^k)) ≤ (2 : ℝ)^W ∧
      ((k * (3 * 2^k) : ℕ) : ℝ) * normalizedLogNorm J ≤ W * Real.log 2 := by
  classical
  let e : S ≃ Fin (Fintype.card S * 1) := Fintype.equivFinOfCardEq (by simp)
  let digits := fun (t : Fin (Fintype.card S * 1) × Bool) (_ : ℤ) =>
    List.replicate (k * (3 * 2^k)) (e.symm t.1)
  obtain ⟨v⟩ := words (n' := Fintype.card S) (l' := 1) 0 digits
    (by intros; simp [digits])
  have hz (t : Fin (Fintype.card S * 1) × Bool) :
      |(0 : ℤ)| ≤ (2 : ℤ)^(waveBit t) * ⌊(0 : ℝ)^3 / 2⌋₊ := by simp
  have hm (s : S) : s ∈ digits (e s, false) 0 := by
    have hpos : 0 < k * (3 * 2^k) := by positivity
    simp [digits, hpos.ne']
  obtain ⟨s⟩ := ‹Nonempty S›
  have hlen : k * (3 * 2^k) ≤ v.length := by
    simpa only [digits, List.length_replicate] using v.hlen (e s, false) 0 (hz _)
  refine ⟨v.J, v.size, v.hJ, v.hsize, fun a => v.hden (e a, false) 0 (hz _) a (hm a),
    fun a => v.hall (e a, false) 0 (hz _) a (hm a), ?_, ?_⟩
  · exact (pow_le_pow_right₀ (le_add_of_nonneg_left
      (mul_nonneg (Nat.cast_nonneg _) v.hsize)) hlen).trans v.hB
  · have hnorm : (1 : ℝ) ≤ Ideal.absNorm v.J := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr v.hJ)
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen)
      (show 0 ≤ normalizedLogNorm v.J from
        div_nonneg (Real.log_nonneg hnorm) (Nat.cast_nonneg _))).trans v.hJlog

end Q484.PositiveSection
