import Q484.Arch.GridEvaluation
import Q484.Arch.ShiftedJet
import Q484.Local.WaveShear

namespace Q484.Readout
open Q484.Arch Q484.Local MvPolynomial

variable {F K I Y V : Type} [Field F] [Field K] [DecidableEq I] {d : ℕ}
  (S : Finset (Fin d → ℕ)) (e : Y ≃ I × ↥S) (π : Equiv.Perm Y)
  (a : I → (Fin d → ℕ) → MvPolynomial V F)

/-- A nontrivial letter permutation changes only the output row.
The marking permutation reindexes both axes. -/
theorem waveShear_polyGridJet_shift (p : Equiv.Perm I) :
    waveShear π ((polyGridJet S a).submatrix
      (fun y => (p.symm (e y).1, (e y).2)) e) =
      shiftedJet S (π.trans e) p a := by
  ext y x
  simp only [waveShear, Matrix.submatrix_apply, polyGridJet, Matrix.of_apply,
    shiftedJet, Equiv.trans_apply, Equiv.symm_apply_eq]
  by_cases h : (e (π y)).1 = p (e (π x)).1 <;> simp [h]

theorem shiftedJet_map_eval (p : Equiv.Perm I) (τ : F →+* K) (v : V → K) :
    ((shiftedJet S e p a).map (MvPolynomial.map τ)).map (eval v) =
      shiftedJet S e p (fun i k => eval v (MvPolynomial.map τ (a i k))) := by
  ext y x
  simp only [shiftedJet, Matrix.map_apply, Matrix.of_apply]
  split <;> simp

theorem waveShear_polyGridJet_eval (τ : F →+* K) (v : V → K) :
    ((waveShear π ((polyGridJet S a).submatrix e e)).map
      (MvPolynomial.map τ)).map (eval v) =
      shiftedJet S (π.trans e) 1 (fun i k => eval v (MvPolynomial.map τ (a i k))) := by
  have h : waveShear π ((polyGridJet S a).submatrix e e) =
      shiftedJet S (π.trans e) 1 a :=
    waveShear_polyGridJet_shift S e π a 1
  rw [h, shiftedJet_map_eval]

theorem polyGridJet_off_block (i j : I × ↥S) (h : i.1 ≠ j.1) :
    polyGridJet S a i j = 0 := by
  simp [polyGridJet, h]

end Q484.Readout

