import Q484.Tensor.SliceShiftPair
import Q484.Tensor.WordScale

namespace Q484.Tensor
open Q484.Smooth MvPolynomial
open scoped NumberField

variable {F K I V : Type} [Field F] [NumberField F] [NormedField K]
  [IsUltrametricDist K] [Fintype I] [DecidableEq I]

theorem sliceShiftPair30 {m s : ℕ} (σ : F →+* K)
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
    (∀ t k, k ∈ waveIndices y → ∀ i j, localPair size ((2 : ℝ)^(-30*P)) (σ (A t (u t k) i j))
      (eval x (sample t (u t k) i j))) →
    (∀ t k, k ∈ waveIndices y → (op t (u t k)).map (MvPolynomial.map σ) = sample t (u t k)) →
    ∀ t i j, localPair (B * size) (B * (2 : ℝ)^(-30*P))
      (σ (((∑ k ∈ waveIndices y, w t k • A t (u t k)) + c t) i j))
      (eval x (MvPolynomial.map σ
        (((∑ k ∈ waveIndices y, (C (w t k) : MvPolynomial V F) • op t (u t k)) + (c t).map C : Matrix I I (MvPolynomial V F)) i j))) := by
  intro op sample pair base t i j
  have hB : 0 ≤ B := (by positivity : 0 ≤ (‖σ (2 : F)‖⁻¹)^bits).trans hb
  have h := stationSum (D := size) ultra (waveIndices y) (fun k => σ (w t k))
    (fun k => σ (A t (u t k) i j)) (fun k => MvPolynomial.map σ (op t (u t k) i j))
    (σ (c t i j)) x hB (by positivity : 0 ≤ (2 : ℝ)^(-30*P))
    (fun k hk => rounded_scalar σ (rounded_integral σ) (rounded_denominator σ bits hb) (hw t k hk))
    ((sliceCorrectionBound σ bits hb (hc t i j)).trans (mul_le_mul_of_nonneg_left hs hB))
    (fun k hk => by
      have eq := congrArg (fun M : Matrix I I (MvPolynomial V K) => M i j) (base t k hk)
      change MvPolynomial.map σ (op t (u t k) i j) = _ at eq
      rw [eq]
      exact pair t k hk i j)
  simpa only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, map_add, map_sum, map_mul, MvPolynomial.map_C, add_comm] using h

theorem sliceShiftPair_budget30 {a P : ℝ} {r s : K} (ha : a ≤ 10 * P)
    (h : localPair ((2 : ℝ)^a * 2^a) ((2 : ℝ)^a * 2^(-30 * P)) r s) :
    localPair ((2 : ℝ)^(2 * a)) ((2 : ℝ)^(-(20 * P))) r s := by
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← two_mul] at h
  exact ⟨h.1, h.2.1, h.2.2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))⟩

theorem propagated_residual20_strong (m P : ℝ) (r n t : ℕ) (hm : 0 ≤ m) (hp : 0 ≤ P)
    (budget : m * ((r : ℝ) + 2) * ((n : ℝ) + (n + 1 : ℝ) * t + 1) ≤ 10 * P) :
    let M := (2 : ℝ)^m
    let B := M * M^(r+1)
    M * ((2 : ℝ)^(-(20 * P)) * M^r) * B^n * (B^(n+1))^t ≤ (2 : ℝ)^(-(10 * P)) := by
  intro M B
  have h2 : (0 : ℝ) < 2 := by norm_num
  have pow2 (x : ℝ) (k : ℕ) : ((2 : ℝ)^x)^k = (2 : ℝ)^(x*k) := by
    rw [Real.rpow_mul h2.le, Real.rpow_natCast]
  unfold B M
  rw [pow2, pow2, ← Real.rpow_add h2, ← Real.rpow_add h2,
    ← Real.rpow_add h2, pow2, pow2, pow2, ← Real.rpow_add h2, ← Real.rpow_add h2]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith

theorem propagated_residual20 (m P : ℝ) (r n t : ℕ) (hm : 0 ≤ m) (hp : 0 ≤ P)
    (budget : m * ((r : ℝ) + 2) * ((n : ℝ) + (n + 1 : ℝ) * t + 1) ≤ 10 * P) :
    let M := (2 : ℝ)^m
    let B := M * M^(r+1)
    M * ((2 : ℝ)^(-(20 * P)) * M^r) * B^n * (B^(n+1))^t ≤ (2 : ℝ)^(-P) := by
  exact (propagated_residual20_strong m P r n t hm hp budget).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))

end Q484.Tensor
