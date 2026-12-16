import Q484.Local.CoefficientHeight

namespace Q484.PositiveSection
open Q484.Local MvPolynomial NumberField

theorem zeroSpecializeSum {I T M F : Type} [Field F] [NumberField F]
    (P : T → M → MvPolynomial I F) (S : T → Finset M) (d L : ℕ) (H : ℝ)
    (hL : 1 ≤ L) (hs : ∀ t, (S t).card ≤ L)
    (hd : ∀ t m, (P t m).totalDegree ≤ d)
    (hc : jointEnvelope (K := F) (fun z => ∃ t m a, (P t m).coeff a = z) H)
    (ha : ∀ (ψ : F →+* ℂ) t m a, ‖ψ ((P t m).coeff a)‖ ≤ Real.exp H) :
    let R := fun t => ∑ m ∈ S t, P t m
    (∀ t, (R t).totalDegree ≤ d) ∧
    jointEnvelope (K := F) (fun z => ∃ t a, (R t).coeff a = z) (H + Real.log L) ∧
    ∀ (ψ : F →+* ℂ) t a, ‖ψ ((R t).coeff a)‖ ≤ Real.exp (H + Real.log L) := by
  classical
  intro R
  have h1 : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have arch (ψ : F →+* ℂ) (t : T) (a : I →₀ ℕ) (B : ℝ)
      (h : ∀ m, ‖ψ ((P t m).coeff a)‖ ≤ Real.exp B) :
      ‖ψ ((R t).coeff a)‖ ≤ Real.exp (B + Real.log L) := by
    unfold R
    rw [coeff_sum, map_sum, Real.exp_add, Real.exp_log (zero_lt_one.trans_le h1),
      mul_comm (Real.exp _)]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun m _ => h m)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hs t)) (Real.exp_pos _).le
  refine ⟨?_, ?_,
    fun ψ t a => arch ψ t a H (fun m => ha ψ t m a)⟩
  · intro t
    unfold R
    exact (totalDegree_finsetSum _ _).trans (Finset.sup_le (fun m _ => hd t m))
  obtain ⟨f,b,hf,hb,hfin,harch,hcost⟩ := hc
  refine ⟨f,fun v => b v + Real.log L,hf,
    fun v => add_nonneg (hb v) (Real.log_nonneg h1),?_,?_,?_⟩
  · rintro v _ ⟨t,a,rfl⟩
    unfold R
    rw [coeff_sum]
    suffices ∀ s : Finset M, v (∑ m ∈ s, (P t m).coeff a) ≤ Real.exp (f v) from this _
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (Real.exp_pos (f v)).le
    | @insert m s hm ih =>
      rw [Finset.sum_insert hm]
      exact (map_add_le_max v _ _).trans (max_le (hfin v _ ⟨t,m,a,rfl⟩) ih)
  · rintro v _ ⟨t,a,rfl⟩
    exact arch v.embedding t a (b v) (fun m => harch v _ ⟨t,m,a,rfl⟩)
  · intro s
    have h : coefficientCost s f (fun v => b v + Real.log L) =
        coefficientCost s f b + Real.log L := by
      simp only [coefficientCost, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        infinite_weight_normalized, one_mul, add_assoc]
    rw [h]
    exact add_le_add (hcost s) le_rfl

end Q484.PositiveSection
