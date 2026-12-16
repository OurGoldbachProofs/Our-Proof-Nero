import Q484.JointCrystal.ResetMarks
import Q484.Height.MarkStability

namespace Q484.JointCrystal
open Q484.Crystal Q484.Readout Q484.Stopping MvPolynomial
open scoped Classical
variable {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem reset_eq_height (i j : J → I) (e : ℂ) (u : I → ℂ × ℂ) (c : J → ℂ) :
    markMatrix i j e u c = Q484.Height.markMatrix i j e 1 u (-c) := by
  rw [← Q484.Height.markFieldMatrix_complex]
  apply Matrix.ext_of_mulVec_single
  intro a
  rw [markMatrix, jetMatrix, LinearMap.toMatrix'_mulVec, Q484.Height.markFieldMatrix_mulVec]
  funext t
  cases t with
  | log l r => fin_cases r <;> simp [jetMap, Q484.Height.markFieldAct, sub_eq_add_neg]
  | center l => simp [jetMap, Q484.Height.markFieldAct, markCross, logPart]
  | _ => simp [jetMap, Q484.Height.markFieldAct]

open Q484.Height in
theorem finite_mark_tests [Finite I] [Finite J] (i j : J → I) (e : ℂ) (k : ℕ) :
    ∃ s : Finset (MarkIndex I J → ℤ), ∀ W : Submodule ℂ (FrameTensor I J k),
      (∀ b ∈ s, ∀ v ∈ W, tensorAction k (Q484.Height.markMatrix i j e 1
        (fun a => ((b (.inl (a,0)) : ℂ), (b (.inl (a,1)) : ℂ)))
        (fun a => (b (.inr a) : ℂ))) v ∈ W) → marksStable i j e W := by
  obtain ⟨s, _, hs⟩ := finite_integral_invariance_tests (1 : MvPolynomial (MarkIndex I J) ℂ)
    one_ne_zero (markTensorDegree i j e 1 k) (markTensorEntry i j e 1 k)
    (markTensorEntry_degree i j e 1 k) tensorMatrixUnit
  refine ⟨s, ?_⟩
  intro W test u c v hv
  rw [reset_eq_height]
  change tensorAction k (Q484.Height.markMatrix i j e 1 u (-c)) v ∈ W
  let x : MarkIndex I J → ℂ := Sum.elim
    (fun p => if p.2 = 0 then (u p.1).1 else (u p.1).2) (-c)
  by_contra h
  obtain ⟨b, hb, bad⟩ := hs W v x (by rw [markTensor_expansion]; simp [x]; exact h)
  rw [markTensor_expansion] at bad
  exact bad (test b hb v hv)

end Q484.JointCrystal

