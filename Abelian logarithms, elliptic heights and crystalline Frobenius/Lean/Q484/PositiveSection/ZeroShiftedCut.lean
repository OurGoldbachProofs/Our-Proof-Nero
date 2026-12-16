import Q484.PositiveSection.ZeroShiftedBudget
import Q484.Smooth.JetLayers

namespace Q484.PositiveSection
open Q484.Local Q484.Arch NumberField MvPolynomial
open scoped Classical
set_option maxHeartbeats 1600000

theorem zeroShiftedCut {F I D U V : Type} [Field F] [NumberField F] [DecidableEq I]
    {l : ℕ} (J : ℕ) (idx : D × I ≃ I × ↥(Q484.Smooth.jetIndices l J))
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
    (hrec : ∀ v ∈ recv, ∀ i, good v i → ∀ u, ∀ j ∈ Q484.Smooth.jetIndices l J, ∀ m, v ((jet u i j).coeff m) ≤ Real.exp (r v))
    (ha : ∀ w i, arch w i → ∀ z, (∃ u j m, (jet u i j).coeff m = z) →
      ‖w.embedding z‖ ≤ Real.exp (a w))
    (hd : ∀ u i j, (jet u i j).totalDegree ≤ degree) :
    let raw := fun u => shiftedJet (Q484.Smooth.jetIndices l J) idx 1 (jet u)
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
  let S := Q484.Smooth.jetIndices l J
  let cut := fun u i j => if j ∈ S then jet u i j else 0
  have eq : (fun u => shiftedJet S idx 1 (jet u)) = (fun u => shiftedJet S idx 1 (cut u)) := by
    funext u
    ext x y : 1
    have hj : (idx x).2.val - (idx y).2.val ∈ S := by
      unfold S
      rw [Q484.Smooth.mem_jetIndices]
      exact lt_of_le_of_lt (Finset.sum_le_sum fun a _ => Nat.sub_le ((idx x).2.val a) ((idx y).2.val a))
        ((Q484.Smooth.mem_jetIndices _ _ _).mp (idx x).2.property)
    simp only [shiftedJet,Matrix.of_apply,cut,if_pos hj]
  rw [eq]
  refine zeroShiftedBudget S idx hidx cut Hrow H Hrecv recv g r a good arch degree ?_
    hg hr ha₀ hc hc' ?_ ?_ ?_ ?_
  · intro i
    obtain ⟨f,w,h₁,h₂,h₃,h₄,h₅⟩ := hrow i
    refine ⟨f,w,h₁,h₂,?_,?_,h₅⟩
    · rintro v _ ⟨u,j,m,rfl⟩
      by_cases hj : j ∈ S
      · simpa only [cut,if_pos hj] using h₃ v _ ⟨u,j,m,rfl⟩
      · simpa [cut,hj] using (Real.exp_pos (f v)).le
    · rintro v _ ⟨u,j,m,rfl⟩
      by_cases hj : j ∈ S
      · simpa only [cut,if_pos hj] using h₄ v _ ⟨u,j,m,rfl⟩
      · simpa [cut,hj] using (Real.exp_pos (w v)).le
  · rintro v hv i hi _ ⟨u,j,m,rfl⟩
    by_cases hj : j ∈ S
    · simpa only [cut,if_pos hj] using hf v hv i hi _ ⟨u,j,m,rfl⟩
    · simpa [cut,hj] using (Real.exp_pos (g v)).le
  · rintro v hv i hi _ ⟨u,j,m,rfl⟩
    by_cases hj : j ∈ S
    · simpa only [cut,if_pos hj] using hrec v hv i hi u j hj m
    · simpa [cut,hj] using (Real.exp_pos (r v)).le
  · rintro v i hi _ ⟨u,j,m,rfl⟩
    by_cases hj : j ∈ S
    · simpa only [cut,if_pos hj] using ha v i hi _ ⟨u,j,m,rfl⟩
    · simpa [cut,hj] using (Real.exp_pos (a v)).le
  · intro u i j
    unfold cut
    split
    · exact hd u i j
    · simp

#print axioms zeroShiftedCut
end Q484.PositiveSection
