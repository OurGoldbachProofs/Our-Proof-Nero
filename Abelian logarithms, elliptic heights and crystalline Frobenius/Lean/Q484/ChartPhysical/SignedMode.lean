import Q484.Smooth.GlobalShiftLetter
import Q484.Smooth.FourierApprox
import Q484.Arch.Translation

namespace Q484.ChartPhysical
open Q484.Smooth Q484.Arch Q484.FourierCut
noncomputable section
set_option maxHeartbeats 2000000
variable {G X : Type} {d : ℕ}

def signedColumns (J : ℕ) (point : G → Fin d → ℝ)
    (v : Fin d → Fin d → ℂ) (label : X → Fin d → ℤ) :
    Matrix (JetIndex d J × G) X ℂ :=
  Matrix.of fun i x => realPhase (point i.2) (label x) *
    ∏ j, complexSymbol v axisFrequency (label x) j ^ (i.1.val j) /
      ((i.1.val j).factorial : ℂ)

private theorem phase_add (x : Fin d → ℝ) (a b : Fin d → ℤ) :
    phaseZ x (a + b) = phaseZ x a + phaseZ x b := by
  simp only [phaseZ, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib,
    mul_add, Complex.ofReal_add]

variable [Fintype G] [DecidableEq G]

theorem signedModeColumn (J : ℕ) (point : G → Fin d → ℝ)
    (v : Fin d → Fin d → ℂ) (label : X → Fin d → ℤ)
    (u : Fin d → ℤ) (x y : X) (hy : label y = label x + u) (i : JetIndex d J × G) :
    (globalShiftLetter J (fun g => realPhase (point g) u) (complexSymbol v axisFrequency u) *
      signedColumns J point v label) i x = signedColumns J point v label i y := by
  have hs : ∀ a ∈ jetIndices d J, ∀ b, b ≤ a → b ∈ jetIndices d J := by
    intro a ha b hb
    exact (mem_jetIndices d J b).mpr (lt_of_le_of_lt
      (Finset.sum_le_sum (fun j _ => hb j)) ((mem_jetIndices d J a).mp ha))
  refine (jetRecur (jetIndices d J) hs (globalJetOrder G d J) (Equiv.refl G)
    (fun g x => realPhase (point g) (label x))
    (fun _ x => complexSymbol v axisFrequency (label x))
    (fun g => realPhase (point g) u) (fun _ => complexSymbol v axisFrequency u) i x).trans ?_
  have hz (j : Fin d) : complexSymbol v axisFrequency (label y) j =
      complexSymbol v axisFrequency u j + complexSymbol v axisFrequency (label x) j := by
    rw [hy, add_comm]
    simp only [complexSymbol, axisFrequency, phase_add, mul_add, Finset.sum_add_distrib]
  have hp : realPhase (point i.2) (label y) =
      realPhase (point i.2) (label x) * realPhase (point i.2) u := by
    rw [hy, realPhase_eq_exp, phase_add, Complex.exp_add, realPhase_eq_exp, realPhase_eq_exp]
  simp only [signedColumns, Matrix.of_apply, hp, hz]
  <;> rfl

variable [Fintype X] [DecidableEq X]

theorem signedMode (J : ℕ) (point : G → Fin d → ℝ)
    (v : Fin d → Fin d → ℂ) (label : X → Fin d → ℤ)
    (hinj : Function.Injective label) (L : ℕ) (c : (Fin d → ℤ) → ℂ)
    (U : Matrix X (JetIndex d J × G) ℂ) (hinv : U * signedColumns J point v label = 1)
    (x : X) (hx : ∀ u ∈ retainedModes d L, ∃ j, label j = label x + u) (y : X) :
    (U * shiftedJet (jetIndices d J) (globalJetOrder G d J) (Equiv.refl G)
      (gridFourier L (fun g u => c u * realPhase (point g) u) (complexSymbol v axisFrequency)) *
      signedColumns J point v label) y x =
        (∑ u ∈ retainedModes d L, c u • modeMatrix label u) y x := by
  let A := fun u => globalShiftLetter J (fun g => realPhase (point g) u)
    (complexSymbol v axisFrequency u)
  have he : shiftedJet (jetIndices d J) (globalJetOrder G d J) (Equiv.refl G)
      (gridFourier L (fun g u => c u * realPhase (point g) u) (complexSymbol v axisFrequency)) =
      ∑ u ∈ retainedModes d L, c u • A u := by
    ext i k
    simp only [A, globalShiftLetter, shiftedJet, Matrix.of_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, stationJetCoeff, gridFourier]
    split <;> simp_all only [if_true, if_false, mul_zero, Finset.sum_const_zero, mul_assoc]
  rw [he, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun u hu => ?_
  obtain ⟨j,hj⟩ := hx u hu
  have hcol : (U * A u * signedColumns J point v label) y x = (1 : Matrix X X ℂ) y j := by
    rw [Matrix.mul_assoc, ← hinv, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (U y i * ·) (signedModeColumn J point v label u x j hj i)
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, hcol, Matrix.smul_apply]
  simp only [Matrix.one_apply, modeMatrix, Matrix.of_apply, ← hj, hinj.eq_iff]

end
end Q484.ChartPhysical
#print axioms Q484.ChartPhysical.signedMode
