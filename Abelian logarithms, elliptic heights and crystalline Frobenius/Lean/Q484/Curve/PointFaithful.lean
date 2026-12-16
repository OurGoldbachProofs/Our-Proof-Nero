import Q484.Curve.KernelFour

namespace Q484.Curve
open Module

variable [DecidableEq DescentField] [DecidableEq (AlgebraicClosure ℚ)]

theorem quinticTrace_nontorsion (hr : finrank ℤ quinticTraceGroup = 2) :
    ∃ P : quinticTraceGroup, ∀ n : ℤ, n • P = 0 → n = 0 := by
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank hr.ge
  refine ⟨v 0, fun n hn => ?_⟩
  have hz : ∑ i : Fin 2, (if i = 0 then n else 0) • v i = 0 := by
    simp [Fin.sum_univ_two, hn]
  exact Fintype.linearIndependent_iff.mp hv (fun i => if i = 0 then n else 0) hz 0

theorem pointFaithful (hr : finrank ℤ quinticTraceGroup = 2) (n : ℤ)
    (h : ∀ x : (descentCurve (AlgebraicClosure ℚ)).Point, n • x = 0) : n = 0 := by
  obtain ⟨P,hP⟩ := quinticTrace_nontorsion hr
  apply hP n
  apply Subtype.ext
  apply Subtype.ext
  funext i
  exact h (P.val.val i)

end Q484.Curve

