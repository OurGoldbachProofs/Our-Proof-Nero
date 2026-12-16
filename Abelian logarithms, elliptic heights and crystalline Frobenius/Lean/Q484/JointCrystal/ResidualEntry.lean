import Q484.JointCrystal.Receiving

namespace Q484.JointCrystal
open Q484.Crystal Q484.Readout MvPolynomial
noncomputable section

variable {ι κ P K : Type} [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]
    [NormedField P] [CharZero P] [NormedField K] {N : ℕ}

theorem direction_bound (k : ℕ) (w : Fin k → Col ι κ) :
    ‖pureCoordinates k (jetDirection ι κ P) w‖ ≤ 1 := by
  unfold pureCoordinates
  rw [norm_prod]
  have h (i : Fin k) : ‖jetDirection ι κ P (w i)‖ ≤ 1 := by
    cases w i <;> simp [jetDirection, Matrix.one_apply] <;> split <;> simp
  generalize (Finset.univ : Finset (Fin k)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (mul_le_of_le_one_right (norm_nonneg _) ih).trans (h i)

/-- Comparing one entry in a common ambient field avoids assuming the
whole field of the true parameters embeds in each finite completion. -/
theorem receiving_entry
    (p : MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) ℚ)
    (mp : MarkIndex ι κ → P) (B : Matrix (Fin 2) (Fin 2) P)
    (c d : Cross ι κ P) (a : Node ι κ N)
    (h : receivingJet p mp B c d a =
      pureCoordinates (2 * degreeBound p) (jetDirection ι κ P))
    (τ : K →+* P) (ht : ∀ x, ‖τ x‖ = ‖x‖)
    (ultra : ∀ x y : P, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (x y : K) (u v : (Fin (2 * degreeBound p) → Col ι κ) → P)
    (hx : τ x = ∑ w, u w * pureCoordinates (2 * degreeBound p) (jetDirection ι κ P) w)
    (hy : τ y = ∑ w, v w * receivingJet p mp B c d a w)
    (δ : ℝ) (hd : 0 ≤ δ) (he : ∀ w, ‖u w - v w‖ ≤ δ) :
    ‖x - y‖ ≤ δ := by
  rw [← ht, map_sub, hx, hy, h, ← Finset.sum_sub_distrib]
  generalize (Finset.univ : Finset (Fin (2 * degreeBound p) → Col ι κ)) = s
  induction s using Finset.induction_on with
  | empty => simpa using hd
  | @insert w s hw ih =>
    rw [Finset.sum_insert hw, ← sub_mul]
    apply (ultra _ _).trans
    refine max_le ?_ ih
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (direction_bound _ w)).trans (he w)

end
end Q484.JointCrystal
