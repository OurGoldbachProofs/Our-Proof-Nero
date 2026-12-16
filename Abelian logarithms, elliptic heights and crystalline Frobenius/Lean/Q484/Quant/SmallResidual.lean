import Q484.Tensor.JetStation
import Q484.Tensor.AllResidual
import Q484.Tensor.LocalPath

namespace Q484.Quant
open NumberField MvPolynomial Q484.Tensor Q484.Criterion Q484.Spectral Q484.Main Q484.Readout

private theorem small_sum {I K : Type} [NormedField K]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (s : Finset I) (g : I → K) {B : ℝ} (hb : 0 ≤ B) (hg : ∀ i, ‖g i‖ ≤ B) :
    ‖∑ i ∈ s, g i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (ultra _ _).trans (max_le (hg i) ih)

/-- Quantitative version of jetStation_local. The common additive lift
cancels and multiplication on the right charges one factor B. -/
theorem small_jet_station {V I F K : Type} [Fintype V] [DecidableEq V]
    [Fintype I] [Field F] [CharZero F] [NormedField K] [CharZero K]
    (σ : F →+* K) (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    {k : ℕ} (a : V → ℤ) (f : MvPolynomial V ℚ)
    (idx : I → I → Fin k → Letter V) (z : V → K) {B δ : ℝ}
    (hB : 1 ≤ B) (hd : 0 ≤ δ)
    (jet : ∀ w, localPair 1 δ (pureCoordinates k (jetDirection V K) w)
      (aeval z (jetTensor k (fun i => (a i : ℚ)) (jetDirection V ℚ) f w)))
    (corr lift : Matrix I I F)
    (hc : ∀ i j, ‖σ (corr i j)‖ ≤ B) (hl : ∀ i j, ‖σ (lift i j)‖ ≤ B)
    (i j : I) :
    localPair B (δ * B)
      (((Matrix.of fun l m => pureCoordinates k (jetDirection V K) (idx l m)) *
        corr.map σ + lift.map σ) i j)
      (eval z (((jetStation F a f idx).map (MvPolynomial.map σ) *
        (corr.map σ).map (C : K →+* MvPolynomial V K) +
        (lift.map σ).map (C : K →+* MvPolynomial V K) : Matrix I I (MvPolynomial V K)) i j)) := by
  have hcomp : σ.comp (algebraMap ℚ F) = algebraMap ℚ K :=
    RingHom.ext fun x => σ.toRatAlgHom.commutes x
  have hj : ∀ l, localPair 1 δ (pureCoordinates k (jetDirection V K) (idx i l))
      (eval z (MvPolynomial.map σ (jetStation F a f idx i l))) := by
    intro l
    simp only [jetStation, Matrix.of_apply, jetCoefficients, map_map, hcomp,
      ← eval₂_eq_eval_map, ← aeval_def]
    exact jet (idx i l)
  have hb := zero_le_one.trans hB
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply,
    map_add, map_sum, map_mul, eval_C]
  refine ⟨(ultra _ _).trans (max_le ?_ (hl i j)),
    (ultra _ _).trans (max_le ?_ (hl i j)), ?_⟩
  · exact small_sum ultra _ _ hb (fun l => by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hj l).1).trans (hc l j))
  · exact small_sum ultra _ _ hb (fun l => by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hj l).2.1).trans (hc l j))
  · rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    exact small_sum ultra _ _ (mul_nonneg hd hb) (fun l => by
      rw [← sub_mul, norm_mul]
      exact mul_le_mul (hj l).2.2 (hc l j) (norm_nonneg _) hd)

/-- A list of corrected jets supplies the station premise of
small_path_residual simultaneously, without a loss depending on width. -/
theorem small_jet_layers {V I F K S : Type} [Fintype V] [DecidableEq V]
    [Fintype I] [Field F] [CharZero F] [NormedField K] [CharZero K]
    (σ : F →+* K) (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    {k : ℕ} (a : V → ℤ) (f : MvPolynomial V ℚ)
    (idx : S → I → I → Fin k → Letter V) (z : V → K) {B δ : ℝ}
    (hB : 1 ≤ B) (hd : 0 ≤ δ)
    (jet : ∀ w, localPair 1 δ (pureCoordinates k (jetDirection V K) w)
      (aeval z (jetTensor k (fun i => (a i : ℚ)) (jetDirection V ℚ) f w)))
    (corr lift : S → Matrix I I F)
    (hc : ∀ s i j, ‖σ (corr s i j)‖ ≤ B) (hl : ∀ s i j, ‖σ (lift s i j)‖ ≤ B)
    (layers : List S) :
    List.Forall₂ (fun (Y : Matrix I I K) (p : Matrix I I (MvPolynomial V K)) =>
      ∀ i j, localPair B (δ * B) (Y i j) (eval z (p i j)))
      (layers.map fun s =>
        (Matrix.of fun i j => pureCoordinates k (jetDirection V K) (idx s i j)) *
          (corr s).map σ + (lift s).map σ)
      (layers.map fun s => (jetStation F a f (idx s)).map (MvPolynomial.map σ) *
        ((corr s).map σ).map (C : K →+* MvPolynomial V K) +
        ((lift s).map σ).map (C : K →+* MvPolynomial V K)) := by
  induction layers with
  | nil => exact .nil
  | cons s _ ih =>
    exact .cons (small_jet_station σ ultra a f (idx s) z hB hd jet
      (corr s) (lift s) (hc s) (hl s)) ih

theorem small_two_norm {F K : Type} [Field F] [NormedField K]
    (σ : F →+* K) (q : ℕ) (hn : (2 : ℝ)⁻¹ ≤ ‖(2 : K)‖) :
    (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖σ ((2 : F) ^ q)‖ := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
    ← inv_pow, map_pow, map_ofNat, norm_pow]
  exact pow_le_pow_left₀ (by norm_num) hn _

theorem small_path_cost {xi B x b : ℝ} (n t : ℕ)
    (hxi : xi ≤ (2 : ℝ) ^ x) (hb : B ≤ (2 : ℝ) ^ b) (hB : 0 ≤ B) :
    xi * (B ^ (n+1) * (B ^ (n+1)) ^ t) ≤
      (2 : ℝ) ^ (x + b * ((n : ℝ) + 1) * ((t : ℝ) + 1)) := by
  have hpow := pow_le_pow_left₀ hB hb (n + 1)
  refine (mul_le_mul hxi
    (mul_le_mul hpow (pow_le_pow_left₀ (by positivity) hpow t) (by positivity)
      (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  push_cast
  ring

/-- Include the extra factor B from the corrected station in the cost. -/
theorem small_path_scale {P cost xi B normTwoQ : ℝ} {n t q : ℕ}
    (hcost : xi * (B ^ (n+1) * (B ^ (n+1)) ^ t) ≤ (2 : ℝ) ^ cost)
    (hq : cost + q ≤ 30 * P)
    (hnorm : (2 : ℝ) ^ (-(q : ℝ)) ≤ normTwoQ) :
    xi * ((2 : ℝ) ^ (-30 * P) * B * B ^ n * (B ^ (n+1)) ^ t) ≤ normTwoQ := by
  calc
    _ = (2 : ℝ) ^ (-30 * P) * (xi * (B ^ (n+1) * (B ^ (n+1)) ^ t)) := by
      rw [pow_succ B n]
      ring
    _ ≤ (2 : ℝ) ^ (-30 * P) * (2 : ℝ) ^ cost :=
      mul_le_mul_of_nonneg_left hcost (by positivity)
    _ ≤ (2 : ℝ) ^ (-(q : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ ≤ _ := hnorm

/-- Unconditional finite-place residuals for the selected polynomial paths.
The station inequality is supplied by small_jet_station for a jet and by
the ordinary station bounds for the other factors. -/
theorem small_path_residual {F I J V : Type} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (s : Finset (Ideal (RingOfIntegers F)))
    (R : Ideal (RingOfIntegers F) → Subring F)
    (K : ↥s → Type) [∀ v, NormedField (K v)] [∀ v, CharZero (K v)]
    (σ : ∀ v, F →+* K v) (hσ : ∀ v, DenseRange (σ v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hr : ∀ v, ∀ a : F, ‖σ v a‖ ≤ 1 → a ∈ R v.val)
    (t d n : ℕ) (L : ∀ v, List (Matrix I I (MvPolynomial V (K v))))
    (D : ∀ v, Matrix I J (MvPolynomial V (K v)))
    (hn : ∀ v, (L v).length = n)
    (hL : ∀ v, ∀ p ∈ L v, ∀ i j, (p i j).totalDegree ≤ d)
    (hD : ∀ v i j, (D v i j).totalDegree ≤ d)
    (x : ∀ v, V → K v) (nodes : ∀ v, V → Fin (t * ((n + 1) * d) + 1) → K v)
    (hnodes : ∀ v a, Function.Injective (nodes v a))
    (W : ∀ v, List (Matrix I I (K v))) (E : ∀ v, Matrix I J (K v))
    (B : ↥s → ℝ) (P : ℝ) (hB : ∀ v, 1 ≤ B v)
    (hw : ∀ v, List.Forall₂ (fun (Y : Matrix I I (K v))
      (p : Matrix I I (MvPolynomial V (K v))) =>
      ∀ i j, localPair (B v) ((2 : ℝ) ^ (-30 * P) * B v) (Y i j)
        (eval (x v) (p i j))) (W v) (L v))
    (he : ∀ v i j, localPair (B v) ((2 : ℝ) ^ (-30 * P) * B v)
      (E v i j) (eval (x v) (D v i j)))
    (A : (Fin t → I) × (Fin t → J) → F)
    (T : Ideal (RingOfIntegers F) → (V → Fin (t * ((n + 1) * d) + 1)) →
      (Fin t → I) × (Fin t → J) → F)
    (hA : ∀ v ij, σ v (A ij) = pathTensor ((W v).prod * E v) ij.1 ij.2)
    (hT : ∀ v a ij, σ v (T v.val a ij) =
      pathTensor (((L v).prod * D v).map (eval (fun u => nodes v u (a u)))) ij.1 ij.2)
    (q : ℕ) (ξ : F) (bound : ↥s → ℝ) (hm : ∀ v, 0 < bound v)
    (hsize : ∀ v a ij, ‖σ v (T v.val a ij)‖ ≤ bound v)
    (cost : ↥s → ℝ) (hcost : ∀ v, ‖σ v ξ‖ * (B v ^ (n+1) * (B v ^ (n+1)) ^ t)
      ≤ (2 : ℝ) ^ cost v) (hq : ∀ v, cost v + q ≤ 30 * P)
    (hnorm : ∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖σ v ((2 : F) ^ q)‖) :
    ∃ c : Ideal (RingOfIntegers F) → (V → Fin (t * ((n + 1) * d) + 1)) → F,
      ∀ m ∈ s, m.IsMaximal → ∀ ij, localMultiple (2 ^ q) (R m : Set F)
        (ξ * (A ij - ∑ a, c m a * T m a ij)) := by
  have hd : ∀ v, 0 < (2 : ℝ) ^ (-30 * P) * B v :=
    fun v => mul_pos (by positivity) (zero_lt_one.trans_le (hB v))
  have hpair := fun v => localPathBounds (ultra v) (L v) (D v) (W v) (E v)
    (x v) (zero_le_one.trans (hB v)) (hd v).le (hw v) (he v)
  simp only [hn] at hpair
  refine all_grid_residual s R K σ hσ ultra hr t ((n+1)*d)
    (fun v => (L v).prod * D v) ?_ x nodes hnodes (fun v => (W v).prod * E v)
    (fun v => B v ^ (n+1)) (fun v => (2 : ℝ) ^ (-30 * P) * B v * B v ^ n)
    (fun v => one_le_pow₀ (hB v))
    (fun v => mul_pos (hd v) (pow_pos (zero_lt_one.trans_le (hB v)) n))
    (fun v i j => (hpair v i j).1) (fun v i j => (hpair v i j).2.1)
    (fun v i j => (hpair v i j).2.2) A T hA hT q ξ bound hm hsize ?_
  · intro v i j
    simpa only [hn] using polynomialPathDegree (L v) (D v) d (hL v) (hD v) i j
  · intro v
    exact small_path_scale (hcost v) (hq v) (hnorm v)

end Q484.Quant
