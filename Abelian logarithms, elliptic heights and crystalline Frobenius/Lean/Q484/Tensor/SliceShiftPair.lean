import Q484.Tensor.ActualSlice
import Q484.Tensor.UniformShift
import Q484.Tensor.RoundedWords

namespace Q484.Tensor
open Q484.Smooth MvPolynomial
open scoped NumberField

variable {F K I V : Type} [Field F] [NumberField F] [NormedField K]
  [IsUltrametricDist K] [Fintype I] [DecidableEq I]

theorem sliceCorrectionBound (σ : F →+* K) (bits : ℕ) {B : ℝ}
    (hb : (‖σ (2 : F)‖⁻¹)^bits ≤ B) {a : F}
    (ha : IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)})^2) a) :
    ‖σ a‖ ≤ B * B := by
  have hp : 0 ≤ (‖σ (2 : F)‖⁻¹)^bits := by positivity
  have h2 : (‖σ (2 : F)‖⁻¹)^(bits + bits) ≤ B * B := by
    rw [pow_add]
    exact mul_le_mul hb hb hp (hp.trans hb)
  apply rounded_scalar σ (rounded_integral σ) (rounded_denominator σ (bits + bits) h2)
  rw [pow_add, Nat.cast_mul, ← Ideal.span_singleton_mul_span_singleton, ← pow_two]
  exact ha

/-- GridFromShifts supplies the two ideal bounds. The last two premises
are the local pair and the base-change identity supplied by uniformShift. -/
theorem sliceShiftPair {m s : ℕ} (σ : F →+* K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (bits : ℕ) (B size P : ℝ) (hb : (‖σ (2 : F)‖⁻¹)^bits ≤ B) (hs : B ≤ size)
    (y : ℝ) (u : Fin (m*s) × Bool → ℕ → ℤ)
    (w : Fin (m*s) × Bool → ℕ → F) (A : Fin (m*s) × Bool → ℤ → Matrix I I F)
    (c : Fin (m*s) × Bool → Matrix I I F)
    (hw : ∀ t k, k ∈ waveIndices y → IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (w t k))
    (hc : ∀ t i j, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)})^2) (c t i j))
    (x : V → K)
    (shift : Fin (m*s) × Bool → ℤ → Matrix I I (MvPolynomial V F))
    (corr lift : Fin (m*s) × Bool → ℤ → Matrix I I F) :
    let op : Fin (m*s) × Bool → ℤ → Matrix I I (MvPolynomial V F) := fun t z => shift t z * (corr t z).map C + (lift t z).map C
    let sample : Fin (m*s) × Bool → ℤ → Matrix I I (MvPolynomial V K) := fun t z => (shift t z).map (MvPolynomial.map σ) *
      ((corr t z).map σ).map C + ((lift t z).map σ).map C
    (∀ t k, k ∈ waveIndices y → ∀ i j, localPair size ((2 : ℝ)^(-40*P)) (σ (A t (u t k) i j))
      (eval x (sample t (u t k) i j))) →
    (∀ t k, k ∈ waveIndices y → (op t (u t k)).map (MvPolynomial.map σ) = sample t (u t k)) →
    ∀ t i j, localPair (B * size) (B * (2 : ℝ)^(-40*P))
      (σ (((∑ k ∈ waveIndices y, w t k • A t (u t k)) + c t) i j))
      (eval x (MvPolynomial.map σ
        (((∑ k ∈ waveIndices y, (C (w t k) : MvPolynomial V F) • op t (u t k)) + (c t).map C : Matrix I I (MvPolynomial V F)) i j))) := by
  intro op sample pair base t i j
  have hB : 0 ≤ B := (by positivity : 0 ≤ (‖σ (2 : F)‖⁻¹)^bits).trans hb
  have h := stationSum (D := size) ultra (waveIndices y) (fun k => σ (w t k))
    (fun k => σ (A t (u t k) i j)) (fun k => MvPolynomial.map σ (op t (u t k) i j))
    (σ (c t i j)) x hB (by positivity : 0 ≤ (2 : ℝ)^(-40*P))
    (fun k hk => rounded_scalar σ (rounded_integral σ) (rounded_denominator σ bits hb) (hw t k hk))
    ((sliceCorrectionBound σ bits hb (hc t i j)).trans (mul_le_mul_of_nonneg_left hs hB))
    (fun k hk => by
      have eq := congrArg (fun M : Matrix I I (MvPolynomial V K) => M i j) (base t k hk)
      change MvPolynomial.map σ (op t (u t k) i j) = _ at eq
      rw [eq]
      exact pair t k hk i j)
  simpa only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, map_add, map_sum, map_mul, MvPolynomial.map_C, add_comm] using h

theorem sliceShiftPair_budget {a P : ℝ} {r s : K} (ha : a ≤ 10 * P)
    (h : localPair ((2 : ℝ)^a * 2^a) ((2 : ℝ)^a * 2^(-40 * P)) r s) :
    localPair ((2 : ℝ)^(2 * a)) ((2 : ℝ)^(-(30 * P))) r s := by
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← two_mul] at h
  exact ⟨h.1, h.2.1, h.2.2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))⟩

end Q484.Tensor




