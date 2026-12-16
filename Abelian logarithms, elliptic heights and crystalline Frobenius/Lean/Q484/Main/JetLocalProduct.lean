import Q484.Tensor.LocalPath
import Q484.Tensor.PathValues

namespace Q484.Main
open MvPolynomial Q484.Tensor

variable {I V F K Ξ : Type} [Fintype I] [DecidableEq I] [Field F] [NormedField K]

/-- A terminal identity allows the empty word. A nonarchimedean sum
does not charge the number of rows at any multiplication. -/
theorem jet_local_product (σ : F →+* K) (x : V → K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (A : Ξ → Matrix I I F) (P : Ξ → Matrix I I (MvPolynomial V F))
    (w : List Ξ) {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (h : ∀ a ∈ w, ∀ i j, localPair B δ (σ (A a i j)) (eval x (MvPolynomial.map σ (P a i j))))
    (i j : I) :
    localPair (B ^ (w.length + 1)) (δ * B ^ w.length)
      (σ ((w.map A).prod i j)) (eval x (MvPolynomial.map σ ((w.map P).prod i j))) := by
  have paired : List.Forall₂ (fun (M : Matrix I I K) (N : Matrix I I (MvPolynomial V K)) =>
      ∀ i j, localPair B δ (M i j) (eval x (N i j)))
      ((w.map A).map (fun M => M.map σ))
      ((w.map P).map (fun N => N.map (MvPolynomial.map σ))) := by
    induction w with
    | nil => exact .nil
    | cons a w ih =>
      exact .cons (h a List.mem_cons_self) (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))
  have terminal : ∀ i j : I, localPair B δ (((1 : Matrix I I F).map σ) i j)
      (eval x (((1 : Matrix I I (MvPolynomial V F)).map (MvPolynomial.map σ)) i j)) := by
    intro r s
    by_cases e : r = s
    · subst s
      simp [localPair, hB, hδ]
    · simp [localPair, Matrix.one_apply, e, zero_le_one.trans hB, hδ]
  have result := localPathBounds ultra _ _ _ _ x (zero_le_one.trans hB) hδ paired terminal i j
  rw [← pathValuesMap, ← pathValuesMap, Matrix.mul_one, Matrix.mul_one] at result
  simpa only [List.length_map, Matrix.map_apply] using result

/-- At a receiving place only the first matrix needs a size bound.
The ten spare precision units pay for every other factor of the word. -/
theorem jet_local_budget (σ : F →+* K) (x : V → K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (A : Ξ → Matrix I I F) (P : Ξ → Matrix I I (MvPolynomial V F))
    {n : ℕ} {m M prec : ℝ} (hm : 0 ≤ m) (hp : 0 ≤ prec)
    (size : m * ((n : ℝ) + 1) ≤ M) (loss : m * n ≤ 10 * prec)
    (w : List Ξ) (hlen : w.length ≤ n)
    (h : ∀ a ∈ w, ∀ i j, ‖σ (A a i j)‖ ≤ (2:ℝ)^m ∧
      ‖σ (A a i j) - eval x (MvPolynomial.map σ (P a i j))‖ ≤ (2:ℝ)^(-50*prec))
    (i j : I) :
    localPair ((2:ℝ)^M) ((2:ℝ)^(-40*prec))
      (σ ((w.map A).prod i j)) (eval x (MvPolynomial.map σ ((w.map P).prod i j))) := by
  have hb : 1 ≤ (2:ℝ)^m := Real.one_le_rpow (by norm_num) hm
  have he : (2:ℝ)^(-50*prec) ≤ (2:ℝ)^m :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have entry (a : Ξ) (ha : a ∈ w) (r s : I) :
      localPair ((2:ℝ)^m) ((2:ℝ)^(-50*prec)) (σ (A a r s))
        (eval x (MvPolynomial.map σ (P a r s))) := by
    obtain ⟨bound, err⟩ := h a ha r s
    refine ⟨bound, ?_, err⟩
    rw [norm_sub_rev] at err
    simpa using (ultra _ _).trans (max_le (err.trans he) bound)
  have v := jet_local_product σ x ultra A P w hb (by positivity) entry i j
  have hlen' : (w.length:ℝ) ≤ n := by exact_mod_cast hlen
  have pow2 (k : ℕ) : ((2:ℝ)^m)^k = (2:ℝ)^(m*k) := by
    rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
  have hsize : ((2:ℝ)^m)^(w.length+1) ≤ (2:ℝ)^M := by
    rw [pow2, Nat.cast_add, Nat.cast_one]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      ((mul_le_mul_of_nonneg_left (add_le_add_left hlen' 1) hm).trans size)
  refine ⟨v.1.trans hsize, v.2.1.trans hsize, v.2.2.trans ?_⟩
  rw [pow2, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith [(mul_le_mul_of_nonneg_left hlen' hm).trans loss]

end Q484.Main
#print axioms Q484.Main.jet_local_product
#print axioms Q484.Main.jet_local_budget
