import Q484.Local.CoefficientHeight

namespace Q484.AddChange
open NumberField Q484.Local

theorem jointEnvelope_linear {X L : Type*} [Field L] [NumberField L]
    {F G : L → Prop} {H A : ℝ}
    (hF : jointEnvelope F H) (hG : jointEnvelope G A) (N : ℕ) :
    jointEnvelope (K := L) (fun z => ∃ (s : Finset X) (f g : X → L),
      s.card ≤ N ∧ (∀ i ∈ s, F (f i)) ∧ (∀ i ∈ s, G (g i)) ∧
      ∑ i ∈ s, f i * g i = z) (H + A + Real.log ((N : ℝ) + 1)) := by
  classical
  obtain ⟨u, a, hu, ha, hfu, hfa, hca⟩ := hF
  obtain ⟨w, b, hw, hb, hgw, hgb, hcb⟩ := hG
  refine ⟨fun v => u v + w v, fun v => a v + b v + Real.log ((N : ℝ) + 1),
    fun v => add_nonneg (hu v) (hw v),
    fun v => add_nonneg (add_nonneg (ha v) (hb v)) (Real.log_nonneg (by simp)), ?_, ?_, ?_⟩
  · rintro v _ ⟨s, f, g, hN, hf, hg, rfl⟩
    clear hN
    induction s using Finset.induction_on with
    | empty => simpa using (Real.exp_pos (u v + w v)).le
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      refine (map_add_le_max v _ _).trans (max_le ?_
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
            (fun j hj => hg j (Finset.mem_insert_of_mem hj))))
      rw [map_mul, Real.exp_add]
      exact mul_le_mul (hfu v _ (hf i (Finset.mem_insert_self _ _)))
        (hgw v _ (hg i (Finset.mem_insert_self _ _))) (NonnegHomClass.apply_nonneg v _)
        (Real.exp_pos _).le
  · rintro v _ ⟨s, f, g, hN, hf, hg, rfl⟩
    rw [map_sum, Real.exp_add, Real.exp_log (by positivity)]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ s, Real.exp (a v + b v) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [map_mul, norm_mul, Real.exp_add]
        exact mul_le_mul (hfa v _ (hf i hi)) (hgb v _ (hg i hi))
          (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left
          ((Nat.cast_le.mpr hN).trans (le_add_of_nonneg_right zero_le_one)) (Real.exp_pos _).le
  · intro s
    have hc := coefficientCost_output s u w (fun _ => 0) a b (fun _ => 0) N
    have hz : coefficientCost s (fun _ => 0) (fun _ => 0) = 0 := by simp [coefficientCost]
    simp only [hz, add_zero] at hc
    rw [hc]
    exact add_le_add (add_le_add (hca s) (hcb s)) le_rfl

end Q484.AddChange
