import Q484.Local.CoefficientHeight

namespace Q484.Local
open NumberField Module MvPolynomial

/-- The family index may include both frequencies and receiving places.
Only the corrected coefficient matrices need simultaneous local bounds. -/
theorem corrected_family_envelope {K V I T : Type*} [Field K] [NumberField K] [Fintype I]
    (raw : V → Matrix I I (MvPolynomial T K)) (U : V → Matrix I I K)
    (B t c : ℕ) (b : FinitePlace K → ℝ) (a : InfinitePlace K → ℝ)
    (X Y A H : ℝ) (hx : 0 ≤ X) (ha : 0 ≤ A)
    (hc : 1 + c * (X * (Y + 1)) ≤ (2 : ℝ) ^ A)
    (hb : ∀ w, 0 ≤ b w) (ha' : ∀ w, 0 ≤ a w)
    (hbudget : ∀ s, coefficientCost s b a ≤ H)
    (hfin : ∀ (w : FinitePlace K) v i j (d : T →₀ ℕ),
      w ((((raw v).map (fun p => p.coeff d)) * U v : Matrix I I K) i j) ≤
        max (w ((2 : K) ^ B))⁻¹ ((2 : ℝ) ^ b w * (w ((t.factorial : K) ^ c))⁻¹))
    (hinf : ∀ (w : InfinitePlace K) v i j (d : T →₀ ℕ),
      ‖w.embedding ((((raw v).map (fun p => p.coeff d)) * U v : Matrix I I K) i j)‖ ≤
        (2 : ℝ) ^ a w + c * (X * ((2 : ℝ) ^ a w * Y + 1))) :
    jointEnvelope (K := K) (fun z => ∃ v i j d,
      ((raw v * (U v).map C : Matrix I I (MvPolynomial T K)) i j).coeff d = z)
      ((B + H + Real.log ((t.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2) := by
  classical
  let y := fun w : FinitePlace K =>
    max (w ((2 : K) ^ B))⁻¹ ((2 : ℝ) ^ b w * (w ((t.factorial : K) ^ c))⁻¹)
  let z := fun w : InfinitePlace K =>
    (2 : ℝ) ^ a w + c * (X * ((2 : ℝ) ^ a w * Y + 1))
  have he (v : V) (i j : I) (d : T →₀ ℕ) :
      ((raw v * (U v).map C : Matrix I I (MvPolynomial T K)) i j).coeff d =
      (((raw v).map (fun p => p.coeff d) * U v : Matrix I I K) i j) := by
    have hm (q : MvPolynomial T K) (u : K) : (q * C u).coeff d = q.coeff d * u := by
      rw [mul_comm, coeff_C_mul, mul_comm]
    simp only [Matrix.mul_apply, Matrix.map_apply, MvPolynomial.coeff_sum, hm]
  refine ⟨fun w => Real.log (max 1 (y w)), fun w => Real.log (max 1 (z w)),
    fun w => Real.log_nonneg (le_max_left _ _), fun w => Real.log_nonneg (le_max_left _ _),
    ?_, ?_, ?_⟩
  · rintro w _ ⟨v,i,j,d,rfl⟩
    rw [he, Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))]
    exact (hfin w v i j d).trans (le_max_right _ _)
  · rintro w _ ⟨v,i,j,d,rfl⟩
    rw [he, Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))]
    exact (hinf w v i j d).trans (le_max_right _ _)
  · intro s
    have h2 : (Function.mulSupport (fun w : FinitePlace K => w ((2 : K) ^ B))).Finite :=
      FinitePlace.hasFiniteMulSupport (pow_ne_zero _ (by norm_num))
    have hf : (Function.mulSupport (fun w : FinitePlace K => w ((t.factorial : K) ^ c))).Finite :=
      FinitePlace.hasFiniteMulSupport (pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero t))
    let S := s ∪ (h2.toFinset ∪ hf.toFinset)
    have hs2 (w : FinitePlace K) (hw : w ∉ S) : w ((2 : K) ^ B) = 1 := by
      by_contra hn
      exact hw (Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inl (h2.mem_toFinset.mpr hn)))))
    have hsf (w : FinitePlace K) (hw : w ∉ S) : w ((t.factorial : K) ^ c) = 1 := by
      by_contra hn
      exact hw (Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inr (hf.mem_toFinset.mpr hn)))))
    have h := number_field_joint_height S B t c hs2 hsf b y a z X Y A hx ha hc
      (fun w _ => hb w) ha' (fun _ _ => le_rfl) (fun _ => le_rfl)
    unfold coefficientCost
    refine le_trans (add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
      (show s ⊆ S from Finset.subset_union_left)
      (fun w _ _ => div_nonneg (Real.log_nonneg (le_max_left 1 (y w))) (by positivity)))
      le_rfl) (h.trans ?_)
    apply mul_le_mul_of_nonneg_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    have hB := hbudget S
    unfold coefficientCost at hB
    linarith

end Q484.Local
