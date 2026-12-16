import Q484.Local.CoefficientHeight

namespace Q484.Local
open NumberField Module Q484.Smooth
open scoped NumberField
variable {K : Type*} [Field K] [NumberField K]

theorem principal_joint_envelope (family : K → Prop) (n : ℕ) (hn : n ≠ 0)
    (B : ℝ) (clear : ∀ x, family x → IdealClears (Ideal.span {(n : 𝓞 K)}) x)
    (arch : ∀ x, family x → ∀ σ : K →+* ℂ, ‖σ x‖ ≤ B) :
    jointEnvelope family (Real.log n + Real.log (max 1 B)) := by
  classical
  have hnK : (n : K) ≠ 0 := by exact_mod_cast hn
  have vp (v : FinitePlace K) : 0 < v (n : K) :=
    lt_of_le_of_ne (NonnegHomClass.apply_nonneg v _) (Ne.symm ((map_ne_zero v).mpr hnK))
  have nonneg (v : FinitePlace K) : 0 ≤ -Real.log (v (n : K)) := by
    apply neg_nonneg.mpr
    exact Real.log_nonpos (vp v).le
      ((show IsNonarchimedean v from fun x y => map_add_le_max v x y).apply_natCast_le_one
        (by simp) (map_one v))
  refine ⟨fun v => -Real.log (v (n : K)), fun _ => Real.log (max 1 B),
    nonneg, fun _ => Real.log_nonneg (le_max_left _ _), ?_, ?_, ?_⟩
  · intro v x hx
    obtain ⟨b,hb⟩ := clear x hx n (Ideal.subset_span (Set.mem_singleton _))
    rw [map_natCast] at hb
    rw [Real.exp_neg, Real.exp_log (vp v), ← one_div, le_div_iff₀ (vp v), mul_comm,
      ← map_mul, hb, ← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one K v.maximalIdeal b
  · intro v x hx
    rw [Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))]
    exact (arch x hx v.embedding).trans (le_max_right _ _)
  · intro s
    have hs : (Function.mulSupport (fun v : FinitePlace K => v (n : K))).Finite :=
      FinitePlace.hasFiniteMulSupport hnK
    let t := s ∪ hs.toFinset
    have ht : ∀ v : FinitePlace K, v ∉ t → v (n : K) = 1 := by
      intro v hv
      by_contra he
      exact hv (Finset.mem_union.mpr (Or.inr (hs.mem_toFinset.mpr he)))
    have cost := finite_integer_binary_cost (K := K) n hn t ht
    have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    have heq : (∑ v ∈ t, -Real.log (v (n : K)) / finrank ℚ K) = Real.log n := by
      rw [← Finset.sum_div, ← Finset.sum_div, div_right_comm] at cost
      rw [← Finset.sum_div]
      exact (div_left_inj₀ h2).mp cost
    unfold coefficientCost
    rw [← Finset.sum_mul, infinite_weight_normalized, one_mul]
    refine add_le_add ?_ le_rfl
    rw [← heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left)
      (fun v _ _ => div_nonneg (nonneg v) (by positivity))

theorem lift_joint_envelope {I V : Type*} (p e : ℕ) (hp : 0 < p)
    (L : V → Matrix I I K) (D : Ideal (𝓞 K))
    (hd : D = Ideal.span {(↑(p ^ (2 * e)) : 𝓞 K)})
    (clear : ∀ v i j, IdealClears D (L v i j))
    (B : ℝ) (arch : ∀ v i j (σ : K →+* ℂ), ‖σ (L v i j)‖ ≤ B) :
    jointEnvelope (K := K) (fun x => ∃ v i j, L v i j = x)
      (2 * (e : ℝ) * Real.log p + Real.log (max 1 B)) := by
  subst D
  have h := principal_joint_envelope (K := K) (fun x => ∃ v i j, L v i j = x)
    (p ^ (2 * e)) (by positivity) B
    (by rintro _ ⟨v,i,j,rfl⟩; exact clear v i j)
    (by rintro _ ⟨v,i,j,rfl⟩; exact arch v i j)
  simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] using h

theorem replacement_output_height {I V T : Type*} [Fintype I]
    (p e : ℕ) (hp : 0 < p) (P : Matrix I I (MvPolynomial T K))
    (U : Matrix I I K) (L : V → Matrix I I K) (D : Ideal (𝓞 K))
    (hd : D = Ideal.span {(↑(p ^ (2 * e)) : 𝓞 K)})
    (clear : ∀ v i j, IdealClears D (L v i j))
    (B : V → ℝ) (arch : ∀ v i j (σ : K →+* ℂ), ‖σ (L v i j)‖ ≤ B v)
    (H G : ℝ)
    (hP : jointEnvelope (K := K) (fun x => ∃ i j d, (P i j).coeff d = x) H)
    (hU : jointEnvelope (K := K) (fun x => ∃ i j, U i j = x) G) (v : V) :
    jointEnvelope (K := K) (fun x => ∃ i j d,
      ((P * U.map MvPolynomial.C + (L v).map MvPolynomial.C :
        Matrix I I (MvPolynomial T K)) i j).coeff d = x)
      (H + G + (2 * (e : ℝ) * Real.log p + Real.log (max 1 (B v))) +
        Real.log ((Fintype.card I : ℝ) + 1)) := by
  apply joint_output_coefficients P U (L v) H G _ hP hU
  subst D
  have h := principal_joint_envelope (K := K) (fun x => ∃ i j, L v i j = x)
    (p ^ (2 * e)) (by positivity) (B v)
    (by rintro _ ⟨i,j,rfl⟩; exact clear v i j)
    (by rintro _ ⟨i,j,rfl⟩; exact arch v i j)
  simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] using h

end Q484.Local
