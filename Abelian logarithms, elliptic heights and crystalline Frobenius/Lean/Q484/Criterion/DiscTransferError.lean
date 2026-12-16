import Q484.Local.DiscMatrixTransfer

namespace Q484.Criterion
open Q484.Local Q484.Arch Q484.Readout MvPolynomial

variable {F L I Y V : Type} [Field F] [NormedField L] [DecidableEq I] {l J : ℕ}

theorem discTransferError (S : Finset (Fin l → ℕ))
    (hj : ∀ j ∈ S, (∑ u, j u) ≤ J) (e : Y ≃ I × ↥S) (Φ p : Equiv.Perm I)
    (σ : F →+* L) (v : V → L) (a : I → (Fin l → ℕ) → MvPolynomial V F)
    (b : I → (Fin l → ℕ) → L) (keep : I → Prop) [DecidablePred keep]
    {ε : ℝ} (hε : 0 ≤ ε)
    (hclose : ∀ x, keep (Φ x) → ∀ j, (∑ u, j u) ≤ J →
      ‖eval v (MvPolynomial.map σ (a (Φ x) j)) - b x j‖ ≤ ε) :
    let original := shiftedJet S e (Φ.trans (p.trans Φ.symm))
      (fun x j => if keep (Φ x) then b x j else eval v (MvPolynomial.map σ (a (Φ x) j)))
    (∀ i j, ‖(original - ((waveShear (shiftPerm S e Φ) (shiftedJet S e p a)).map
      (MvPolynomial.map σ)).map (eval v)) i j‖ ≤ ε) := by
  intro original
  have shear : waveShear (shiftPerm S e Φ) (shiftedJet S e p a) =
      shiftedJet S e (Φ.trans (p.trans Φ.symm)) (fun x => a (Φ x)) := by
    ext i j
    simp [waveShear, shiftedJet, shiftPerm, Equiv.eq_symm_apply]
  rw [shear, shiftedJet_map_eval]
  have deg (i j : Y) : (∑ u, ((e i).2.val - (e j).2.val) u) ≤ J :=
    (Finset.sum_le_sum (fun u _ => Nat.sub_le ((e i).2.val u) ((e j).2.val u))).trans
      (hj _ (e i).2.property)
  intro i j
  simp only [original, Matrix.sub_apply, shiftedJet, Matrix.of_apply]
  split
  · by_cases hk : keep (Φ (e j).1)
    · rw [if_pos hk, norm_sub_rev]
      exact hclose _ hk _ (deg i j)
    · rw [if_neg hk, sub_self, norm_zero]
      exact hε
  · simpa using hε

end Q484.Criterion
