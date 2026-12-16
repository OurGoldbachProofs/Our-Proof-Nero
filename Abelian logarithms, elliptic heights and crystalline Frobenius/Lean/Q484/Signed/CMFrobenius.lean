import Q484.Signed.CMClosure
import Q484.Signed.CMCommon
import Q484.Signed.CMShape
import Q484.Signed.CMDiagonal

namespace Q484.Signed
open Q484.Crystal
variable {L : Type*} [Field L]
local notation "M₂" => Matrix (Fin 2) (Fin 2) L

/-- Lines 3876–3888. The input is the action of arithmetic Frobenius
on a CM endomorphism in its eigenbasis, together with rationality
of the characteristic polynomial. -/
theorem cm_frobenius_trdeg (F : Type*) [Field F] [Algebra F L]
    (J P Q T : M₂) {a b : L} (hab : a ≠ b)
    (act : J * !![a,0;0,b] = !![a,0;0,b] * J ∨ J * !![a,0;0,b] = !![b,0;0,a] * J)
    (htr : J.trace ∈ (⊥ : IntermediateField F L))
    (hd : J.det ∈ (⊥ : IntermediateField F L)) (hne : J.det ≠ 0)
    (hp : P ∈ cmMatrices (⊥ : IntermediateField F L).toSubfield)
    (hq : Q ∈ cmMatrices (⊥ : IntermediateField F L).toSubfield)
    (ht : T = Q * J * P) :
    Algebra.trdeg F (IntermediateField.adjoin F
      (Set.range (fun ij : Fin 2 × Fin 2 => T ij.1 ij.2))) ≤ 1 := by
  rcases act with h | h
  · have e := cmCommuteDiagonal J hab h
    exact cm_diagonal_trdeg F J P Q T (congrArg (fun M : M₂ => M 0 1) e)
      (congrArg (fun M : M₂ => M 1 0) e) htr hp hq ht
  · exact cm_matrix_trdeg F J P Q J T hab h
      ((⊥ : IntermediateField F L).neg_mem hd) (neg_ne_zero.mpr hne)
      (cmSwapSquare J hab h) hp hq (Subring.subset_closure (Set.mem_insert _ _)) ht

theorem cm_common_closure (F : Type*) [Field F] [Algebra F L]
    (A B : (Matrix (Fin 2) (Fin 2) F)ˣ) (X Y : M₂)
    (h : (algebraMap F L).mapMatrix A.val * X = Y * (algebraMap F L).mapMatrix B.val)
    (hy : Algebra.trdeg F (IntermediateField.adjoin F
      (Set.range (fun ij : Fin 2 × Fin 2 => Y ij.1 ij.2))) ≤ 1) :
    Algebra.trdeg F (algebraicClosure (IntermediateField.adjoin F
      (Set.range (fun ij : Fin 2 × Fin 2 => X ij.1 ij.2))) L) ≤ 1 := by
  apply cm_closure_trdeg
  rw [cmCommon A B X Y h]
  exact hy

end Q484.Signed
