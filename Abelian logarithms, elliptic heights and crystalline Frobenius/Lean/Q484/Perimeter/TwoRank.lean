import Q484.Rank.MatrixSplit
import Q484.Spectral.AdjacentNetwork
import Q484.Spectral.IncidentProduct

namespace Q484.Perimeter
open Q484.Spectral
open scoped Classical
noncomputable section

/-! Appendix B, lines 5321–5323. The two local maps act by left and
right multiplication. All rank factorizations are over the reals. -/

private def twoMatrixValue (Q : OrdinarySystem Bool) {d : ℕ}
    (C : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Q.value (fun _ => Fin d) (fun x => (C (x false) (x true) : ℂ))

private theorem twoMatrixValue_mul (Q : OrdinarySystem Bool) {d r : ℕ}
    (L : Matrix (Fin r) (Fin d) ℝ) (C : Matrix (Fin d) (Fin d) ℝ)
    (R : Matrix (Fin d) (Fin r) ℝ) :
    twoMatrixValue Q (L * C * R) ≤ twoMatrixValue Q C := by
  let A : Bool → Matrix (Fin r) (Fin d) ℂ := fun b i j =>
    if b then (R j i : ℂ) else (L i j : ℂ)
  let V := fun x : Bool → Fin d => (C (x false) (x true) : ℂ)
  have hc : contractSites (d := fun _ : Bool => Fin r) (e := fun _ => Fin d) A V =
      fun x => ((L * C * R) (x false) (x true) : ℂ) := by
    funext x
    unfold contractSites
    letI : DecidableEq Bool := fun a b => Classical.propDecidable (a = b)
    refine ((twoSites (fun _ => Fin d)).sum_comp
      (fun y : ∀ _ : Bool, Fin d => (∏ i, A i (x i) (y i)) * V y)).symm.trans ?_
    rw [Fintype.sum_prod_type, Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Fintype.prod_bool, A, V, twoSites] <;> ring
  have h := Q.mono (fun _ => Fin r) (fun _ => Fin d) A V
  rw [hc] at h
  exact h

private theorem twoMatrixValue_one (Q : OrdinarySystem Bool) (r : ℕ) :
    twoMatrixValue Q (1 : Matrix (Fin r) (Fin r) ℝ) = (r : ℝ) := by
  let V : Fin r → (Bool → Unit) → ℂ := fun _ _ => 1
  let e : Fin r ≃ Fin r × Unit := (Equiv.prodPUnit (Fin r)).symm
  have he : (fun x : Bool → Fin r =>
      blockTensor (d := fun _ : Bool => Unit) V (fun i => e (x i))) =
      fun x => ((1 : Matrix (Fin r) (Fin r) ℝ) (x false) (x true) : ℂ) := by
    funext x
    unfold blockTensor
    rw [Finset.sum_eq_single (x false)]
    · by_cases h : x false = x true
      · have hh : ∀ i, (e (x i)).1 = x false := by
          intro i
          cases i
          · rfl
          · exact h.symm
        rw [ite_eq_left hh]
        simp [V, Matrix.one_apply, h]
      · have hh : ¬ ∀ i, (e (x i)).1 = x false := fun heq => h (heq true).symm
        rw [ite_eq_right hh]
        simp [Matrix.one_apply, h]
    · intro j _ hj
      exact ite_eq_right (fun h => hj (h false).symm)
    · simp
  have hr := Q.relabel (D := fun _ => Fin r) (E := fun _ => Fin r × Unit)
    (fun _ => e) (blockTensor (d := fun _ : Bool => Unit) V)
  rw [he, Q.add (fun _ => Unit) (Fin r) V] at hr
  exact hr.trans (by simp [V, Q.unit 1 one_ne_zero])

theorem twoSite_rank (Q : OrdinarySystem Bool) {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) :
    Q.value (fun _ => Fin d) (fun x => (C (x false) (x true) : ℂ)) = (C.rank : ℝ) := by
  obtain ⟨U,V,W,R,hU,hW,hR⟩ := Q484.Rank.rankFactor C
  have upper := twoMatrixValue_mul Q U (1 : Matrix (Fin C.rank) (Fin C.rank) ℝ) V
  have lower := twoMatrixValue_mul Q W C R
  rw [Matrix.mul_one, hU, twoMatrixValue_one] at upper
  rw [hW, hR, twoMatrixValue_one] at lower
  exact le_antisymm upper lower

end
end Q484.Perimeter
