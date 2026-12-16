import Q484.Local.OtherBaseCost
import Q484.Mixed.ClearUnit

namespace Q484.Local
open NumberField Module MvPolynomial Q484.AddChange

variable {K σ τ ι : Type} [Field K] [NumberField K]

private theorem otherEvaluationOne (b : MvPolynomial (σ ⊕ τ) K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      (x : τ → F) (H : ℝ), 0 ≤ H → jointEnvelope (K := F) (fun z => z ∈ Set.range x) H →
      ∃ h : FinitePlace F → ℝ, (∀ v, 0 ≤ h v) ∧
        (∀ q : Finset (FinitePlace F), (∑ v ∈ q, h v / finrank ℚ F) ≤ C * (1 + H)) ∧
        ∀ v : FinitePlace F, ∀ y : σ → F, (∀ i, v (y i) ≤ 1) →
          v (aeval (Sum.elim y x) b) ≤ Real.exp (h v) := by
  classical
  induction b using MvPolynomial.induction_on with
  | C a =>
    have hclear : ∃ M : ℕ, 0 < M ∧ IsIntegral ℤ ((M : K) * a) := by
      by_cases ha : a = 0
      · exact ⟨1, one_pos, by rw [ha, mul_zero]; exact (0 : 𝓞 K).property⟩
      obtain ⟨M,hM,hm,_⟩ := Q484.Mixed.clearUnit (Units.mk0 a ha)
      exact ⟨M,hM,hm⟩
    obtain ⟨M,hM,hm⟩ := hclear
    have hl : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M from hM))
    refine ⟨Real.log M, hl, ?_⟩
    intro F _ _ _ x H hH _
    refine ⟨fun v => Real.log ((v (M : F))⁻¹), integerLog_nonneg M, ?_, ?_⟩
    · intro q
      exact (integerCost_le M hM q).trans (le_mul_of_one_le_right hl
        (le_add_of_nonneg_right hH))
    intro v y _
    have hp : 0 < v (M : F) := v.val.pos (Nat.cast_ne_zero.mpr hM.ne')
    have hint : IsIntegral ℤ (algebraMap K F ((M : K) * a)) :=
      IsIntegral.map (IsScalarTower.toAlgHom ℤ K F) hm
    have hv : v (algebraMap K F ((M : K) * a)) ≤ 1 := by
      rw [← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one F v.maximalIdeal
        (⟨algebraMap K F ((M : K) * a), hint⟩ : 𝓞 F)
    rw [map_mul (algebraMap K F), map_natCast, map_mul, mul_comm] at hv
    rw [aeval_C, Real.exp_log (inv_pos.mpr hp), ← one_div]
    exact (le_div_iff₀ hp).mpr hv
  | add b c hb hc =>
    obtain ⟨B,hB,hb⟩ := hb
    obtain ⟨D,hD,hc⟩ := hc
    refine ⟨B + D, add_nonneg hB hD, ?_⟩
    intro F _ _ _ x H hH hx
    obtain ⟨f,hf,sf,ef⟩ := hb F x H hH hx
    obtain ⟨g,hg,sg,eg⟩ := hc F x H hH hx
    refine ⟨fun v => f v + g v, fun v => add_nonneg (hf v) (hg v), ?_, ?_⟩
    · intro q
      simp only [add_div, Finset.sum_add_distrib, add_mul]
      exact add_le_add (sf q) (sg q)
    intro v y hy
    rw [map_add]
    exact (map_add_le_max v _ _).trans (max_le
      ((ef v y hy).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (hg v))))
      ((eg v y hy).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hf v)))))
  | mul_X b i hb =>
    obtain ⟨B,hB,hb⟩ := hb
    refine ⟨B + 1, add_nonneg hB zero_le_one, ?_⟩
    intro F _ _ _ x H hH hx
    obtain ⟨f,hf,sf,ef⟩ := hb F x H hH hx
    obtain ⟨g,a,hg,ha,eg,_,sg⟩ := hx
    refine ⟨fun v => f v + g v, fun v => add_nonneg (hf v) (hg v), ?_, ?_⟩
    · intro q
      have harch : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) / finrank ℚ F * a v :=
        Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (ha v)
      simp only [add_div, Finset.sum_add_distrib, add_mul, one_mul]
      exact add_le_add (sf q) (((le_add_of_nonneg_right harch).trans (sg q)).trans
        (le_add_of_nonneg_left zero_le_one))
    intro v y hy
    rw [map_mul, aeval_X, map_mul, Real.exp_add]
    refine mul_le_mul (ef v y hy) ?_ (NonnegHomClass.apply_nonneg v _) (Real.exp_pos _).le
    cases i with
    | inl j => exact (hy j).trans (by simpa using Real.exp_le_exp.mpr (hg v))
    | inr j => exact eg v _ ⟨j,rfl⟩

theorem otherEvaluation [Fintype ι] (b : ι → MvPolynomial (σ ⊕ τ) K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      (x : τ → F) (H : ℝ), 0 ≤ H → jointEnvelope (K := F) (fun z => z ∈ Set.range x) H →
      ∃ h : FinitePlace F → ℝ, (∀ v, 0 ≤ h v) ∧
        (∀ q : Finset (FinitePlace F), (∑ v ∈ q, h v / finrank ℚ F) ≤ C * (1 + H)) ∧
        ∀ v : FinitePlace F, ∀ y : σ → F, (∀ i, v (y i) ≤ 1) →
          ∀ s, v (aeval (Sum.elim y x) (b s)) ≤ Real.exp (h v) := by
  classical
  choose B hB hb using fun s => otherEvaluationOne (b s)
  refine ⟨∑ s, B s, Finset.sum_nonneg fun s _ => hB s, ?_⟩
  intro F _ _ _ x H hH hx
  choose f hf sf ef using fun s => hb s F x H hH hx
  refine ⟨fun v => ∑ s, f s v, fun v => Finset.sum_nonneg fun s _ => hf s v, ?_, ?_⟩
  · intro q
    simp only [Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun s _ => sf s q
  intro v y hy s
  exact (ef s v y hy).trans (Real.exp_le_exp.mpr
    (Finset.single_le_sum (f := fun i => f i v) (fun i _ => hf i v) (Finset.mem_univ s)))

end Q484.Local


