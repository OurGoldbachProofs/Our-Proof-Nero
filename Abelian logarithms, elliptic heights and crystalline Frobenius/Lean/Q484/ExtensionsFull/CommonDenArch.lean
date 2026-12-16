import Q484.ExtensionsFull.IntegerGlobal
import Q484.ExtensionsFull.LetterMassWord
import Q484.Tensor.GridSelect
import Q484.Smooth.GridJointSize

namespace Q484.ExtensionsFull
open Q484.Smooth Q484.Criterion Q484.Tensor MvPolynomial
set_option maxHeartbeats 1800000

theorem commonArch {F I J V : Type} [Field F] [Fintype I] [DecidableEq I]
    {n d : ℕ} {W C₀ D M gridBound : ℝ}
    (τ : F →+* ℂ) (x : ℝ)
    (u : Fin n × Bool → ℕ → ℤ) (w : Fin n × Bool → ℕ → F)
    (c : Fin n × Bool → Matrix I I F)
    (op : Fin n × Bool → ℤ → Matrix I I (MvPolynomial V F))
    (out : Matrix J I F) (input : Matrix I J F)
    (hw : ∀ t k, ‖τ (w t k)‖ ≤ W) (hc : ∀ t i j, ‖τ (c t i j)‖ ≤ C₀)
    (ho : ∀ i j, ‖τ (out i j)‖ ≤ D) (hi : ∀ i j, ‖τ (input i j)‖ ≤ D)
    (he : ∀ t k, k ∈ waveIndices x → ∀ i j,
      let p := op t (u t k) i j
      p.totalDegree ≤ d ∧ ∑ e ∈ p.support, ‖τ (p.coeff e)‖ ≤ M)
    (hW : 0 ≤ W) (hC : 0 ≤ C₀) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (y : V → ℤ) (hy : ∀ v, |(y v : ℝ)| ≤ gridBound) :
    let poly := fun t => (∑ k ∈ waveIndices x, (C (w t k) : MvPolynomial V F) • op t (u t k)) +
      (c t).map C
    let term := sliceMatrix poly word (out.map C) (input.map C)
    let B := (Fintype.card I : ℝ)^(n+1) * D^2 *
      (((waveIndices x).card : ℝ) * (W * (M * (max 1 gridBound)^d)) + C₀)^n
    (∀ i j, ‖τ ((term.map (eval (fun v => (y v : F)))) i j)‖ ≤ B) ∧
    ∀ (a : F) i j, ‖τ ((a • term.map (eval (fun v => (y v : F)))) i j)‖ ≤ ‖τ a‖ * B := by
  intro poly term B
  let z := fun v => (y v : F)
  have hbound (t k) (hk : k ∈ waveIndices x) (i j) :
      ‖τ (((op t (u t k)).map (eval z)) i j)‖ ≤ M * (max 1 gridBound)^d :=
    integer_grid_eval τ (fun v (_ : Fin 1) => y v) gridBound (fun v _ => hy v)
      (fun _ => 0) _ (he t k hk i j).1 (he t k hk i j).2
  have hp (t i j) : ‖τ (((poly t).map (eval z)) i j)‖ ≤
      ((waveIndices x).card : ℝ) * (W * (M * (max 1 gridBound)^d)) + C₀ := by
    have h := stationSize τ (waveIndices x) (w t)
      (fun k => (op t (u t k)).map (eval z)) (c t) (fun k _ => hw t k)
      (hbound t) (hc t) i j
    simpa only [poly, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, map_add, map_sum, map_mul, eval_C] using h
  have ht (i j) : ‖τ ((term.map (eval z)) i j)‖ ≤ B := by
    unfold term
    have hout : (out.map (C : F →+* MvPolynomial V F)).map (eval z) = out := by
      ext a b : 1
      simp
    have hin : (input.map (C : F →+* MvPolynomial V F)).map (eval z) = input := by
      ext a b : 1
      simp
    rw [sliceMatrix_map, hout, hin, sliceMatrix_sliceK]
    simpa only [B, word_length] using sliceK_size (fun t => (poly t).map (eval z))
      word out input τ hD (by positivity :
        0 ≤ ((waveIndices x).card : ℝ) * (W * (M * (max 1 gridBound)^d)) + C₀)
      hp ho hi (i.1, i.2, j)
  refine ⟨ht,?_⟩
  intro a i j
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (ht i j) (norm_nonneg _)

#print axioms commonArch
end Q484.ExtensionsFull
