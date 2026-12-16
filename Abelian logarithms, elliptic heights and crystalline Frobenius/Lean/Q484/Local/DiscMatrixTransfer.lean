import Q484.Readout.GridInterface
import Q484.Readout.ShiftConjugate

namespace Q484.Local
open Q484.Arch Q484.Readout MvPolynomial

variable {F L I Y V : Type} [Field F] [NormedField L] [DecidableEq I] {l J : ℕ}

theorem discMatrixTransfer (S : Finset (Fin l → ℕ))
    (hj : ∀ j ∈ S, (∑ u, j u) ≤ J) (e : Y ≃ I × ↥S) (Φ p : Equiv.Perm I)
    (σ : F →+* L) (v : V → L) (a : I → (Fin l → ℕ) → MvPolynomial V F)
    (b : I → (Fin l → ℕ) → L) (keep : I → Prop) [DecidablePred keep]
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hclose : ∀ x, keep (Φ x) → ∀ j, (∑ u, j u) ≤ J →
      ‖eval v (MvPolynomial.map σ (a (Φ x) j)) - b x j‖ ≤ ε)
    (hsize : ∀ x, keep (Φ x) → ∀ j, (∑ u, j u) ≤ J → ‖b x j‖ ≤ M) :
    let original := shiftedJet S e (Φ.trans (p.trans Φ.symm))
      (fun x j => if keep (Φ x) then b x j else eval v (MvPolynomial.map σ (a (Φ x) j)))
    (∀ i j, ‖(original - ((waveShear (shiftPerm S e Φ) (shiftedJet S e p a)).map
      (MvPolynomial.map σ)).map (eval v)) i j‖ ≤ ε) ∧
    ∀ i j, keep (Φ (e j).1) → ‖original i j‖ ≤ M := by
  intro original
  have shear : waveShear (shiftPerm S e Φ) (shiftedJet S e p a) =
      shiftedJet S e (Φ.trans (p.trans Φ.symm)) (fun x => a (Φ x)) := by
    ext i j
    simp [waveShear, shiftedJet, shiftPerm, Equiv.eq_symm_apply]
  rw [shear, shiftedJet_map_eval]
  have deg (i j : Y) : (∑ u, ((e i).2.val - (e j).2.val) u) ≤ J :=
    (Finset.sum_le_sum (fun u _ => Nat.sub_le ((e i).2.val u) ((e j).2.val u))).trans
      (hj _ (e i).2.property)
  constructor
  · intro i j
    simp only [original, Matrix.sub_apply, shiftedJet, Matrix.of_apply]
    split
    · by_cases hk : keep (Φ (e j).1)
      · rw [if_pos hk, norm_sub_rev]
        exact hclose _ hk _ (deg i j)
      · rw [if_neg hk, sub_self, norm_zero]
        exact hε
    · simpa using hε
  · intro i j hk
    simp only [original, shiftedJet, Matrix.of_apply, if_pos hk]
    split
    · exact hsize _ hk _ (deg i j)
    · simpa using hM

theorem discMatrixTransferZero (S : Finset (Fin l → ℕ))
    (hj : ∀ j ∈ S, (∑ u, j u) ≤ J) (e : Y ≃ I × ↥S) (Φ p : Equiv.Perm I)
    (σ : F →+* L) (v : V → L) (a : I → (Fin l → ℕ) → MvPolynomial V F)
    (b : I → (Fin l → ℕ) → L) (keep : I → Prop) [DecidablePred keep]
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hoff : ∀ y, ¬ keep y → ∀ j, (∑ u, j u) ≤ J → a y j = 0)
    (hclose : ∀ x, keep (Φ x) → ∀ j, (∑ u, j u) ≤ J →
      ‖eval v (MvPolynomial.map σ (a (Φ x) j)) - b x j‖ ≤ ε)
    (hsize : ∀ x, keep (Φ x) → ∀ j, (∑ u, j u) ≤ J → ‖b x j‖ ≤ M) :
    let original := shiftedJet S e (Φ.trans (p.trans Φ.symm))
      (fun x j => if keep (Φ x) then b x j else 0)
    (∀ i j, ‖(original - ((waveShear (shiftPerm S e Φ) (shiftedJet S e p a)).map
      (MvPolynomial.map σ)).map (eval v)) i j‖ ≤ ε) ∧
    ∀ i j, ‖original i j‖ ≤ M := by
  intro original
  have shear : waveShear (shiftPerm S e Φ) (shiftedJet S e p a) =
      shiftedJet S e (Φ.trans (p.trans Φ.symm)) (fun x => a (Φ x)) := by
    ext i j
    simp [waveShear, shiftedJet, shiftPerm, Equiv.eq_symm_apply]
  rw [shear, shiftedJet_map_eval]
  have deg (i j : Y) : (∑ u, ((e i).2.val - (e j).2.val) u) ≤ J :=
    (Finset.sum_le_sum (fun u _ => Nat.sub_le ((e i).2.val u) ((e j).2.val u))).trans
      (hj _ (e i).2.property)
  constructor
  · intro i j
    simp only [original, Matrix.sub_apply, shiftedJet, Matrix.of_apply]
    split
    · by_cases hk : keep (Φ (e j).1)
      · rw [if_pos hk, norm_sub_rev]
        exact hclose _ hk _ (deg i j)
      · rw [if_neg hk, hoff _ hk _ (deg i j), map_zero, map_zero, sub_zero, norm_zero]
        exact hε
    · simpa using hε
  · intro i j
    simp only [original, shiftedJet, Matrix.of_apply]
    split
    · split
      · exact hsize _ (by assumption) _ (deg i j)
      · simpa using hM
    · simpa using hM

end Q484.Local
