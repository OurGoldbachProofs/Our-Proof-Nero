import Q484.Tensor.HeightWhole
import Q484.Tensor.SliceBound
import Q484.Smooth.StationSize

namespace Q484.Criterion
open Q484.Smooth Q484.Tensor MvPolynomial

set_option maxHeartbeats 900000 in
theorem wholeSampleBound {F I V : Type} [Field F] [Fintype I] [DecidableEq I]
    {H m N s bits U M T r : ℕ} (τ : F →+* ℂ) (x : V → F) (scale : F)
    (y : ℝ) (u : Fin (m*s) × Bool → ℕ → ℤ)
    (w : Fin (m*s) × Bool → ℕ → F) (c : Fin (m*s) × Bool → Matrix I I F)
    (out : Matrix (sliceEndpoint H m N s) I F) (input : Matrix I (sliceEndpoint H m N s) F)
    (op : Fin (m*s) × Bool → ℤ → Matrix I I (MvPolynomial V F))
    (height : WholeHeight bits U M T r w c out input)
    {A B : ℝ} (ha : ‖τ scale‖ ≤ A) (hb : 0 ≤ B)
    (h : ∀ t k, k ∈ waveIndices y → ∀ i j, ‖τ (eval x (op t (u t k) i j))‖ ≤ B)
    (p : (Fin (m*s) → Bool) × sliceEndpoint H m N s) (q : sliceEndpoint H m N s) :
    let poly := fun t => (∑ k ∈ waveIndices y, (C (w t k) : MvPolynomial V F) •
      op t (u t k)) + (c t).map C
    ‖τ ((scale • (sliceMatrix poly word (out.map C) (input.map C)).map (eval x)) p q)‖ ≤
      A * ((Fintype.card I : ℝ)^(m*s+1) * (2^M + 2 / (2 : ℝ)^bits)^2 *
        (((waveIndices y).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * B) +
          (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) *
            (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits))^(m*s)) := by
  intro poly
  obtain ⟨hw,hc,ho,hi⟩ := height
  have node (t : Fin (m*s) × Bool) (i j : I) :
      ‖τ (((poly t).map (eval x)) i j)‖ ≤
        ((waveIndices y).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * B) +
          (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) *
            (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits) := by
    have ht := stationSize τ (waveIndices y) (w t)
      (fun k => (op t (u t k)).map (eval x)) (c t)
      (fun k _ => hw t k τ) (fun k hk => h t k hk) (hc t τ) i j
    simpa only [poly, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, map_add, map_sum, map_mul, eval_C] using ht
  have hout : (out.map C).map (eval x) = out := by ext; simp
  have hin : (input.map C).map (eval x) = input := by ext; simp
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, norm_mul, sliceMatrix_map, hout, hin]
  refine mul_le_mul ha ?_ (norm_nonneg _) ((norm_nonneg _).trans ha)
  simpa only [word_length] using sliceMatrix_size (fun t => (poly t).map (eval x))
    word out input τ (a := 2^M + 2 / (2 : ℝ)^bits)
    (b := ((waveIndices y).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * B) +
      (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits))
    (by positivity) (by positivity) node (ho τ) (hi τ) p q

end Q484.Criterion
