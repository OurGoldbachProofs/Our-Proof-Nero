import Q484.Smooth.JetWord

namespace Q484.Smooth
open Matrix
noncomputable section

variable {R : Type*} [Fintype R] [DecidableEq R] {d J : ℕ} {K : Type*} [Field K]

def tensorJetWord (K : Type*) [Field K] (J : ℕ) (w : R → List (Fin d)) :
    Matrix (R → JetIndex d J) (R → JetIndex d J) K :=
  Matrix.of fun a b => ∏ r, ((w r).map (jetPartial K J)).prod (a r) (b r)

def tensorJetColumn (J : ℕ) (z : R → Fin d → K) (a : R → JetIndex d J) : K :=
  ∏ r, multiJetColumn J (z r) (a r)

variable [CharZero K]

theorem tensorJet_factor (z : R → Fin d → K) (w : R → List (Fin d))
    (a : R → JetIndex d J) :
    (tensorJetWord K J w *ᵥ tensorJetColumn J z) a =
      ∏ r, (((w r).map (jetPartial K J)).prod *ᵥ multiJetColumn J (z r)) (a r) := by
  simp only [Matrix.mulVec, dotProduct, tensorJetWord, Matrix.of_apply,
    tensorJetColumn, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun r b =>
    ((w r).map (jetPartial K J)).prod (a r) b * multiJetColumn J (z r) b)).symm

theorem tensorJet_interior (z : R → Fin d → K) (w : R → List (Fin d))
    (a : R → JetIndex d J) (h : ∀ r, jetDegree (a r).val + (w r).length < J) :
    (tensorJetWord K J w *ᵥ tensorJetColumn J z) a =
      (∏ r, ((w r).map (z r)).prod) * tensorJetColumn J z a := by
  rw [tensorJet_factor, tensorJetColumn, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro r _
  rw [jetWord_column, if_pos (h r)]

theorem tensorJet_boundary (z : R → Fin d → K) (w : R → List (Fin d))
    (a : R → JetIndex d J) (r : R) (h : J ≤ jetDegree (a r).val + (w r).length) :
    (tensorJetWord K J w *ᵥ tensorJetColumn J z) a = 0 := by
  rw [tensorJet_factor]
  apply Finset.prod_eq_zero (Finset.mem_univ r)
  rw [jetWord_column, if_neg (not_lt.mpr h)]

end
end Q484.Smooth
