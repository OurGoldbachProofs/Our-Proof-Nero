import Q484.PositiveSection.ZeroShiftedBounds

namespace Q484.PositiveSection
open Q484.Local Q484.Arch NumberField MvPolynomial
open scoped Classical
set_option maxHeartbeats 1600000

theorem zeroShiftedBudget {F I D U V : Type} [Field F] [NumberField F] [DecidableEq I]
    {l : ℕ} (S : Finset (Fin l → ℕ)) (idx : D × I ≃ I × ↥S)
    (hidx : ∀ k i, (idx (k,i)).1 = i)
    (jet : U → I → (Fin l → ℕ) → MvPolynomial V F)
    (Hrow H Hrecv : ℝ) (recv : Finset (FinitePlace F))
    (g r : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ)
    (good : FinitePlace F → I → Prop) (arch : InfinitePlace F → I → Prop)
    (degree : ℕ)
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u j m, (jet u i j).coeff m = z) Hrow)
    (hg : ∀ v, 0 ≤ g v) (hr : ∀ v, 0 ≤ r v) (ha₀ : ∀ w, 0 ≤ a w)
    (hc : ∀ s, coefficientCost s g a ≤ H)
    (hc' : ∀ s, coefficientCost s r (fun _ => 0) ≤ Hrecv)
    (hf : ∀ v ∉ recv, ∀ i, good v i → ∀ z, (∃ u j m, (jet u i j).coeff m = z) → v z ≤ Real.exp (g v))
    (hrec : ∀ v ∈ recv, ∀ i, good v i → ∀ z, (∃ u j m, (jet u i j).coeff m = z) → v z ≤ Real.exp (r v))
    (ha : ∀ w i, arch w i → ∀ z, (∃ u j m, (jet u i j).coeff m = z) →
      ‖w.embedding z‖ ≤ Real.exp (a w))
    (hd : ∀ u i j, (jet u i j).totalDegree ≤ degree) :
    let raw := fun u => shiftedJet S idx 1 (jet u)
    let b := fun v => (g v + r v) / Real.log 2
    let aa := fun w => a w / Real.log 2
    (∀ i, jointEnvelope (K := F) (fun z => ∃ u k t m, (raw u (k,i) (t,i)).coeff m = z) Hrow) ∧
    (∀ u (i j : D × I), i.2 ≠ j.2 → raw u i j = 0) ∧
    (∀ (v : FinitePlace F) u m i, good v i → ∀ k t, v ((raw u (k,i) (t,i)).coeff m) ≤ (2:ℝ)^b v) ∧
    (∀ (w : InfinitePlace F) u m i, arch w i → ∀ k t,
      ‖w.embedding ((raw u (k,i) (t,i)).coeff m)‖ ≤ (2:ℝ)^aa w) ∧
    (∀ u i j, (raw u i j).totalDegree ≤ degree) ∧
    (∀ v, 0 ≤ b v) ∧ (∀ w, 0 ≤ aa w) ∧
    ∀ s, coefficientCost s b aa ≤ (H + Hrecv) / Real.log 2 := by
  intro raw b aa
  have logpos := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have e (x : ℝ) : (2:ℝ)^(x / Real.log 2) = Real.exp x := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),mul_div_cancel₀ _ logpos.ne']
  have hfin (v : FinitePlace F) (i : I) (hi : good v i) (z : F)
      (hz : ∃ u j m, (jet u i j).coeff m = z) : v z ≤ (2:ℝ)^b v := by
    unfold b
    rw [e]
    by_cases h : v ∈ recv
    · exact (hrec v h i hi z hz).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hg v)))
    · exact (hf v h i hi z hz).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (hr v)))
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := zeroShiftedBounds S idx hidx jet Hrow b aa good arch degree
    hrow hfin (fun w i hi z hz => by unfold aa; rw [e]; exact ha w i hi z hz) hd
  refine ⟨h₁,h₂,h₃,h₄,h₅,fun v => div_nonneg (add_nonneg (hg v) (hr v)) logpos.le,
    fun w => div_nonneg (ha₀ w) logpos.le,?_⟩
  intro s
  have cc := add_le_add (hc s) (hc' s)
  rw [← coefficientCost_add] at cc
  simp only [add_zero] at cc
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right cc logpos.le)
  simp only [coefficientCost,b,aa,add_div,Finset.sum_div,← mul_div_assoc,div_right_comm
    _ (Real.log 2) (Module.finrank ℚ F : ℝ)]

#print axioms zeroShiftedBudget
end Q484.PositiveSection
