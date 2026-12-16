import Q484.Arch.FourierJet

namespace Q484.Arch

variable {I : Type*} [DecidableEq I] {d : ℕ}

/-- Original order for the simultaneous correction, with jet index
second. Character localization uses the swapped order. -/
noncomputable def gridJet (S : Finset (Fin d → ℕ)) (a : I → (Fin d → ℕ) → ℂ) :
    Matrix (I × ↥S) (I × ↥S) ℂ :=
  Matrix.of fun y x => if y.1 = x.1 then jetMulMatrix S (a x.1) y.2 x.2 else 0

theorem gridJet_block (S : Finset (Fin d → ℕ)) (a : I → (Fin d → ℕ) → ℂ)
    (y x : I × ↥S) (h : y.1 ≠ x.1) : gridJet S a y x = 0 := by
  simp [gridJet, h]

noncomputable def gridFourier (L : ℕ) (c : I → (Fin d → ℤ) → ℂ)
    (z : (Fin d → ℤ) → Fin d → ℂ) (x : I) (k : Fin d → ℕ) : ℂ :=
  ∑ u ∈ retainedModes d L, c x u * ∏ i, z u i ^ k i / ((k i).factorial : ℂ)

theorem gridJet_error {L H J B q : ℕ} {A C : ℝ}
    (hl : 0 < L) (ha : 1 ≤ A) (hc : 0 ≤ C) (cut : 8 * C ≤ L)
    (cost : (2 : ℝ) ^ H * (A * (2 * L)) ^ J * (4 * (L : ℝ) + 1) ^ d ≤ 2 ^ B)
    (hb : B ≤ q) (hd : J + d < q)
    (S : Finset (Fin d → ℕ)) (hj : ∀ k ∈ S, (∑ i, k i) ≤ J)
    (c : I → (Fin d → ℤ) → ℂ) (z : (Fin d → ℤ) → Fin d → ℂ)
    (hz : ∀ u i, ‖z u i‖ ≤ A * (shellRadius u : ℝ))
    (hdec : ∀ x u, 0 < shellRadius u →
      ‖c x u‖ ≤ (2 : ℝ) ^ H * (C / (shellRadius u : ℝ)) ^ q)
    (a : I → (Fin d → ℕ) → ℂ) (bad : Finset I)
    (hs : ∀ x ∉ bad, ∀ k : Fin d → ℕ, (∑ i, k i) ≤ J →
      HasSum (fun u => c x u * ∏ i, z u i ^ k i / ((k i).factorial : ℂ)) (a x k))
    (x : I × ↥S) (hx : x.1 ∉ bad) (y : I × ↥S) :
    ‖gridJet S a y x - gridJet S (gridFourier L c z) y x‖ ≤ (1 / 2 : ℝ) ^ q := by
  by_cases he : y.1 = x.1
  · simp only [gridJet, Matrix.of_apply, he, if_true, jetMulMatrix]
    split
    · have hj' : (∑ i, (y.2.val - x.2.val) i) ≤ J :=
        (Finset.sum_le_sum (fun i _ => Nat.sub_le (y.2.val i) (x.2.val i))).trans
          (hj y.2.val y.2.property)
      apply retained_error hl (zero_le_one.trans ha) hc cut cost hb hd _ (hs _ hx _ hj')
      intro h u hu
      have hp : 0 < shellRadius u :=
        lt_of_le_of_lt (Nat.zero_le _) (mem_freqShell.mp hu).1
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_right (hdec _ u hp) (norm_nonneg _)).trans ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (shellJet_coeff hu ha _ (hz u) _ hj') (by positivity)
    · simp
  · simp [gridJet, he]

theorem gridBad_card [Fintype I] (S : Finset (Fin d → ℕ)) (bad : Finset I)
    (R : ℕ) (h : bad.card * R ^ 40 ≤ Fintype.card I) :
    (Finset.univ (α := ↥S) ×ˢ bad).card * R ^ 40 ≤ Fintype.card (↥S × I) := by
  rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ h

end Q484.Arch
