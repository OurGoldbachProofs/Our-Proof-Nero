import Q484.Quant.JetUniform
import Q484.Quant.Ratio

namespace Q484.Quant
open Filter MvPolynomial Asymptotics Q484.Readout Q484.Main Q484.Tensor

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K] [CharZero K]

theorem anchor_eval_cast (f : MvPolynomial ι ℤ) (a : ι → ℤ) :
    aeval (fun i => (a i : K)) (MvPolynomial.map (algebraMap ℤ ℚ) f) =
      (eval a f : K) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add, hf, hg, Int.cast_add]
  | mul_X f i hf => simp only [map_mul, map_X, aeval_X, eval_X, hf, Int.cast_mul]

theorem jet_sequence (k : ℕ) (anchors : Finset (ι → ℤ)) (z : ι → K)
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (p : ℕ) (hp : p.Prime)
    (hnorm : ∀ x : ℤ, ‖(x : K)‖ = (padicNorm p (x : ℚ) : ℝ))
    (f : ℕ → MvPolynomial ι ℤ) (a : ℕ → ι → ℤ) {C e : ℝ}
    (ha : ∀ n, a n ∈ anchors) (hne : ∀ n, eval (a n) (f n) ≠ 0)
    (hb : ∀ n, ∀ q : ℕ, q.Prime →
      (padicNorm q ((eval (a n) (f n) : ℤ) : ℚ) : ℝ)⁻¹ ≤ C * coeffHeight (f n))
    (hH : Tendsto (fun n => coeffHeight (f n)) atTop atTop)
    (small : ∀ (P A : ℕ → ℝ) (B : ℝ), 0 < B →
      (∀ᶠ n in atTop, 0 < P n) →
      (fun n => Real.log (P n)) =O[atTop] (fun n => Real.log (coeffHeight (f n)) ^ e) →
      (∀ᶠ n in atTop, 0 < A n ∧ Real.log (A n) ≤ B * Real.log (coeffHeight (f n))) →
      ∀ᶠ n in atTop, ‖aeval z (MvPolynomial.map (algebraMap ℤ ℚ) (f n))‖ * A n ≤
        (2 : ℝ) ^ (-40 * P n))
    (P : ℕ → ℝ) (hP : Tendsto P atTop atTop)
    (hg : (fun n => Real.log (P n)) =O[atTop] (fun n => Real.log (coeffHeight (f n)) ^ e)) :
    ∀ᶠ n in atTop, ∀ w : Fin k → Letter ι,
      localPair 1 ((2 : ℝ) ^ (-30 * P n)) (pureCoordinates k (jetDirection ι K) w)
        (aeval z (jetTensor k (fun i => (a n i : ℚ)) (jetDirection ι ℚ)
          (MvPolynomial.map (algebraMap ℤ ℚ) (f n)) w)) := by
  have hratio := ratio_precision (F := fun n => aeval z (MvPolynomial.map (algebraMap ℤ ℚ) (f n)))
    (C := C) hH hne (fun n => by rw [hnorm]; exact hb n p hp) small
    (hP.eventually (eventually_gt_atTop 0)) hg
  filter_upwards [hratio,hP.eventually (jet_uniform_localPair k anchors z ultra)] with n h hj
  apply hj (a n) (ha n) (MvPolynomial.map (algebraMap ℤ ℚ) (f n))
  rwa [anchor_eval_cast]

end Q484.Quant
