import Q484.Local.JetTailBridge

namespace Q484.ReceivingFull
open MvPolynomial
noncomputable section

/-! Section 3.4, lines 989–996. The fixed ratio θ is an upper bound for
the evaluation radius divided by the chart radius. The joint Gauss bound
and coefficient extraction may together use two P bits. -/

def taylorOrder (P θ : ℝ) : ℕ := ⌈82 * P / Real.logb 2 (1 / θ)⌉₊

theorem taylorDecay {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    0 < Real.logb 2 (1 / θ) ∧ (2 : ℝ) ^ (-Real.logb 2 (1 / θ)) = θ := by
  constructor
  · have h : 1 < 1 / θ := (lt_div_iff₀ hθ).mpr (by simpa using hθ1)
    exact div_pos (Real.log_pos h) (Real.log_pos (by norm_num))
  · rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (by positivity),
      one_div, inv_inv]

theorem taylorOrder_eq (P θ : ℝ) :
    taylorOrder P θ = ⌈(41 / Real.logb 2 (1 / θ)) * (2 * P)⌉₊ := by
  unfold taylorOrder
  congr 1
  ring

theorem taylorScale {c : ℝ} (hc : 0 < c) : 41 ≤ c * (41 / c) := by
  rw [← mul_div_assoc, mul_comm c, mul_div_cancel_right₀ _ hc.ne']

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
  {I J F V : Type*} [Field F]

theorem taylorTail (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (a : ℕ → K) (z value : K) {δ M P θ : ℝ} (hz : ‖z‖ < δ)
    (series : value = ∑' n : ℕ, a n * z ^ n)
    (gauss : ∀ n, ‖a n‖ * δ ^ n ≤ M)
    (cost : M ≤ (2 : ℝ) ^ (2 * P)) (ratio : ‖z‖ / δ ≤ θ)
    (hp : 0 ≤ P) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ‖value - ∑ n ∈ Finset.range (taylorOrder P θ + 1), a n * z ^ n‖ ≤
      (2 : ℝ) ^ (-40 * (2 * P)) := by
  obtain ⟨hc, he⟩ := taylorDecay hθ hθ1
  rw [taylorOrder_eq]
  exact Q484.Local.receivingSeriesTail ultra a z value hz series gauss cost
    (ratio.trans he.symm.le) (by positivity) hc (taylorScale hc)

theorem taylorMatrixTail (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (a : I → J → ℕ → K) (z : K) (original : Matrix I J K)
    {δ M P θ : ℝ} (hz : ‖z‖ < δ)
    (series : ∀ i j, original i j = ∑' n : ℕ, a i j n * z ^ n)
    (gauss : ∀ i j n, ‖a i j n‖ * δ ^ n ≤ M)
    (cost : M ≤ (2 : ℝ) ^ (2 * P)) (ratio : ‖z‖ / δ ≤ θ)
    (hp : 0 ≤ P) (hθ : 0 < θ) (hθ1 : θ < 1) :
    let shift : Matrix I J K := Matrix.of fun i j =>
      ∑ n ∈ Finset.range (taylorOrder P θ + 1), a i j n * z ^ n
    ∀ i j, ‖(original - shift) i j‖ ≤ (2 : ℝ) ^ (-40 * (2 * P)) := by
  intro shift i j
  exact taylorTail ultra (a i j) z _ hz (series i j) (gauss i j) cost ratio hp hθ hθ1

theorem taylorJetTail (φ : F →+* K) (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (original : Matrix I I K) (shift : Matrix I I (MvPolynomial V F))
    (x : V → K) (a : I → I → ℕ → K) (z : K)
    {δ M P θ : ℝ} (hz : ‖z‖ < δ)
    (series : ∀ i j, original i j = ∑' n : ℕ, a i j n * z ^ n)
    (gauss : ∀ i j n, ‖a i j n‖ * δ ^ n ≤ M)
    (cost : M ≤ (2 : ℝ) ^ (2 * P)) (ratio : ‖z‖ / δ ≤ θ)
    (hp : 0 ≤ P) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hshift : ∀ i j, eval x (MvPolynomial.map φ (shift i j)) =
      ∑ n ∈ Finset.range (taylorOrder P θ + 1), a i j n * z ^ n) :
    ∀ i j, ‖(original - (shift.map (MvPolynomial.map φ)).map (eval x)) i j‖ ≤
      (2 : ℝ) ^ (-40 * (2 * P)) := by
  intro i j
  rw [Matrix.sub_apply, Matrix.map_apply, Matrix.map_apply, hshift]
  exact taylorTail ultra (a i j) z _ hz (series i j) (gauss i j) cost ratio hp hθ hθ1

end
end Q484.ReceivingFull
