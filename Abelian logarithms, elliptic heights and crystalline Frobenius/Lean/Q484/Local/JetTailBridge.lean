import Q484.Local.JetPolynomial
import Q484.Local.ReceivingTail

namespace Q484.Local
open MvPolynomial

variable {F K I V : Type*} [Field F] [NormedField K]

/-- Scalar extension leaves the outer Taylor support unchanged. -/
theorem jetPolynomial_map (φ : F →+* K) (keep : Finset (V →₀ ℕ))
    (jet : I → I → (V →₀ ℕ) → MvPolynomial V F) :
    (jetPolynomial keep jet).map (MvPolynomial.map φ) =
      jetPolynomial keep (fun i j a => MvPolynomial.map φ (jet i j a)) := by
  ext i j : 2
  simp only [Matrix.map_apply, jetPolynomial, Matrix.of_apply, map_sum, map_mul,
    MvPolynomial.map_monomial, map_one]

/-- The uncorrected approximation required by the second local input of
uniformWave, with the shift matrix still defined over the coefficient field. -/
theorem jetTailBridge [Fintype I] [DecidableEq I]
    (φ : F →+* K) (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (original : Matrix I I K) (shift : Matrix I I (MvPolynomial V F))
    (jet : I → I → (V →₀ ℕ) → MvPolynomial V F) (z : V → K)
    {r δ H c P C : ℝ} (hr : 0 ≤ r) (hz : ∀ i, ‖z i‖ ≤ r) (margin : r < δ)
    (ratio : r / δ ≤ (2 : ℝ) ^ (-c)) (hp : 0 ≤ P) (hc : 0 < c)
    (small : H ≤ P) (scale : 41 ≤ c * C)
    (keep : Finset (V →₀ ℕ))
    (trunc : ∀ a : V →₀ ℕ, (∑ k ∈ a.support, a k) ≤ ⌈C * P⌉₊ → a ∈ keep)
    (hshift : shift = jetPolynomial keep jet)
    (gauss : ∀ i j a, ‖eval z (MvPolynomial.map φ (jet i j a))‖ *
      δ ^ (∑ k ∈ a.support, a k) ≤ (2 : ℝ) ^ H)
    (series : ∀ i j, HasSum (fun a => eval z (MvPolynomial.map φ (jet i j a)) *
      ∏ k ∈ a.support, z k ^ a k) (original i j)) :
    ∀ i j, ‖(original - (shift.map (MvPolynomial.map φ)).map (eval z)) i j‖ ≤
      (2 : ℝ) ^ (-40 * P) := by
  rw [hshift, jetPolynomial_map]
  have ht := jetPolynomial_precision ultra original original 1 0
    (fun i j a => MvPolynomial.map φ (jet i j a)) z hr hz margin ratio hp hc small
    scale keep trunc gauss series
  intro i j
  have he := ht (by
    intro u v
    simp only [sub_self, mul_zero, add_zero, sub_zero, Matrix.zero_apply, norm_zero]
    positivity) i j
  simpa only [mul_one, add_zero] using he

/-- A receiving flow is univariate along a fixed tangent direction. Only
the finite polynomial identity needs to be compared with the algebraic
shift. The infinite expansion and its Gauss majorant stay in K. -/
theorem receivingJetTailBridge {L : Type*} [NontriviallyNormedField L] [CompleteSpace L]
    (φ : F →+* L) (ultra : ∀ x y : L, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (original : Matrix I I L) (shift : Matrix I I (MvPolynomial V F))
    (x : V → L) (a : I → I → ℕ → L) (z : L)
    {δ c P C : ℝ} (hz : ‖z‖ < δ)
    (series : ∀ i j, original i j = ∑' n : ℕ, a i j n * z ^ n)
    (gauss : ∀ i j n, ‖a i j n‖ * δ ^ n ≤ (2 : ℝ) ^ P)
    (ratio : ‖z‖ / δ ≤ (2 : ℝ) ^ (-c))
    (hp : 0 ≤ P) (hc : 0 < c) (scale : 41 ≤ c * C)
    (hshift : ∀ i j, eval x (MvPolynomial.map φ (shift i j)) =
      ∑ n ∈ Finset.range (⌈C * P⌉₊ + 1), a i j n * z ^ n) :
    ∀ i j, ‖(original - (shift.map (MvPolynomial.map φ)).map (eval x)) i j‖ ≤
      (2 : ℝ) ^ (-40 * P) := by
  intro i j
  rw [Matrix.sub_apply, Matrix.map_apply, Matrix.map_apply, hshift]
  exact receivingSeriesTail ultra (a i j) z _ hz (series i j) (gauss i j)
    le_rfl ratio hp hc scale

/-- The direction and every coefficient may still depend polynomially
on the interpolation variables. Only retained coefficients need models
over F. -/
theorem receivingPolynomialTail {L : Type*} [NontriviallyNormedField L] [CompleteSpace L]
    (φ : F →+* L) (ultra : ∀ x y : L, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (original : Matrix I I L) (q : MvPolynomial V F)
    (b : I → I → ℕ → MvPolynomial V F)
    (x : V → L) (a : I → I → ℕ → L) (z : L)
    {δ c P C : ℝ} (hz : ‖z‖ < δ)
    (series : ∀ i j, original i j = ∑' n : ℕ, a i j n * z ^ n)
    (gauss : ∀ i j n, ‖a i j n‖ * δ ^ n ≤ (2 : ℝ) ^ P)
    (ratio : ‖z‖ / δ ≤ (2 : ℝ) ^ (-c))
    (hp : 0 ≤ P) (hc : 0 < c) (scale : 41 ≤ c * C)
    (hq : eval x (MvPolynomial.map φ q) = z)
    (hb : ∀ i j n, n ≤ ⌈C * P⌉₊ → eval x (MvPolynomial.map φ (b i j n)) = a i j n) :
    let shift : Matrix I I (MvPolynomial V F) := Matrix.of fun i j =>
      ∑ n ∈ Finset.range (⌈C * P⌉₊ + 1), b i j n * q ^ n
    ∀ i j, ‖(original - (shift.map (MvPolynomial.map φ)).map (eval x)) i j‖ ≤
      (2 : ℝ) ^ (-40 * P) := by
  intro shift
  apply receivingJetTailBridge φ ultra original shift x a z hz series gauss ratio hp hc scale
  intro i j
  simp only [shift, Matrix.of_apply, map_sum, map_mul, map_pow, hq]
  apply Finset.sum_congr rfl
  intro n hn
  rw [hb i j n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))]

end Q484.Local
