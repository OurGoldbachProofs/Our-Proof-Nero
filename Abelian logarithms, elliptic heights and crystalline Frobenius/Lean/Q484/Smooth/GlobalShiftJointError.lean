import Q484.Smooth.GlobalShiftProduct

namespace Q484.Smooth
variable {R A G : Type} [Fintype R] [DecidableEq R] [DecidableEq A] {d J : ℕ}
   {B ε : ℝ}

private theorem jointProdError (f g : R → ℂ) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hf : ∀ i, ‖f i‖ ≤ B) (hg : ∀ i, ‖g i‖ ≤ B) (he : ∀ i, ‖f i - g i‖ ≤ ε)
    (s : Finset R) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ (s.card : ℝ) * ε * B^(s.card-1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_notMem hi]
    by_cases hs : s = ∅
    · simpa [hs] using he i
    have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
    have ht : ‖∏ j ∈ s, g j‖ ≤ B^s.card := by
      clear ih hp hs hi
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j t hj ht =>
        rw [Finset.prod_insert hj,Finset.card_insert_of_notMem hj,norm_mul,pow_succ']
        exact mul_le_mul (hg j) ht (norm_nonneg _) hB
    rw [show f i * (∏ j ∈ s, f j) - g i * (∏ j ∈ s, g j) =
      f i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j) + (f i - g i) * (∏ j ∈ s, g j) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    refine (add_le_add (mul_le_mul (hf i) ih (norm_nonneg _) hB)
      (mul_le_mul (he i) ht (norm_nonneg _) hε)).trans ?_
    rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    have hx : B^(s.card-1) * B = B^s.card := by
      rw [← pow_succ,Nat.sub_add_cancel hp]
    exact le_of_eq (by linear_combination (s.card : ℝ) * ε * hx)

theorem globalShiftJointError (A : Type) [DecidableEq A]
    (L E : R → Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ)
    (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hl : ∀ r i j, ‖L r i j‖ ≤ B) (hu : ∀ r i j, ‖L r i j + E r i j‖ ≤ B)
    (he : ∀ r i j, ‖E r i j‖ ≤ ε)
    (i j : (A × (R → G)) × (R → JetIndex d J)) :
    ‖(globalShiftJoint A (L+E) - globalShiftJoint A L) i j‖ ≤
      (Fintype.card R : ℝ) * ε * B^(Fintype.card R-1) := by
  let x := (multiJointRows A R G d J i).2
  let y := (multiJointRows A R G d J j).2
  change ‖(1 : Matrix A A ℂ) i.1.1 j.1.1 * (∏ r, (L r (x r) (y r) + E r (x r) (y r))) -
    (1 : Matrix A A ℂ) i.1.1 j.1.1 * (∏ r, L r (x r) (y r))‖ ≤ _
  by_cases h : i.1.1 = j.1.1
  · simp only [Matrix.one_apply,h,ite_true,one_mul]
    simpa using jointProdError (fun r => L r (x r) (y r) + E r (x r) (y r))
      (fun r => L r (x r) (y r)) hB hε (fun r => hu r _ _) (fun r => hl r _ _)
      (fun r => by simpa using he r (x r) (y r)) Finset.univ
  · simp only [Matrix.one_apply,h,ite_false,zero_mul,sub_zero,norm_zero]
    positivity

end Q484.Smooth




