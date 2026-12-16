import Q484.Readout.GridInterface

open Q484.Arch Q484.Readout MvPolynomial
namespace Q484.Local

theorem receivingEval {P F W I Y V : Type} [Field F] [DecidableEq I] {d J : ℕ}
    (K : P → Type) [∀ v, NormedField (K v)] [∀ v, Algebra F (K v)]
    (S : Finset (Fin d → ℕ)) (hj : ∀ k ∈ S, (∑ l, k l) ≤ J)
    (idx : Y ≃ I × ↥S) (π : P → Equiv.Perm Y)
    (jet : W → I → (Fin d → ℕ) → MvPolynomial V F)
    (b : ∀ v, W → I → (Fin d → ℕ) → K v) (x : ∀ v, V → K v) (prec m : ℝ)
    (ht : ∀ v u i (k : Fin d → ℕ), (∑ l, k l) ≤ J →
      ‖b v u i k - eval (x v) (MvPolynomial.map (algebraMap F (K v)) (jet u i k))‖ ≤
        (2 : ℝ)^(-40 * prec))
    (ho : ∀ v u i (k : Fin d → ℕ), (∑ l, k l) ≤ J → ‖b v u i k‖ ≤ (2 : ℝ)^m) :
    (∀ v u i j, ‖(shiftedJet S ((π v).trans idx) 1 (b v u) -
      ((waveShear (π v) ((polyGridJet S (jet u)).submatrix idx idx)).map
        (MvPolynomial.map (algebraMap F (K v)))).map (eval (x v))) i j‖ ≤
        (2 : ℝ)^(-40 * prec)) ∧
    (∀ v u i j, ‖shiftedJet S ((π v).trans idx) 1 (b v u) i j‖ ≤ (2 : ℝ)^m) := by
  have hdiff (e : Y ≃ I × ↥S) (i j : Y) :
      (∑ l, ((e i).2.val - (e j).2.val) l) ≤ J :=
    (Finset.sum_le_sum (fun l _ => Nat.sub_le ((e i).2.val l) ((e j).2.val l))).trans
      (hj _ (e i).2.property)
  constructor
  · intro v u i j
    rw [waveShear_polyGridJet_eval]
    simp only [Matrix.sub_apply, shiftedJet, Matrix.of_apply]
    split
    · exact ht v u _ _ (hdiff ((π v).trans idx) i j)
    · rw [sub_zero, norm_zero]
      positivity
  · intro v u i j
    simp only [shiftedJet, Matrix.of_apply]
    split
    · exact ho v u _ _ (hdiff ((π v).trans idx) i j)
    · rw [norm_zero]
      positivity

end Q484.Local
