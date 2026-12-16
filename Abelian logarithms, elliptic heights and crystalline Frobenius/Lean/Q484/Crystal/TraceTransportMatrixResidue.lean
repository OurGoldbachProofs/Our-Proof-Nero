import Q484.Crystal.TraceTransportMatrixAction
import Q484.Crystal.TraceTransportDualResidue
import Q484.Crystal.TraceTransportDual

namespace Q484.Crystal
universe u
variable {R : Type u} [CommRing R] {D₀ : Ideal R} {g : DividedPowers D₀} {N M : ℕ}

theorem TraceFrobAction.matrix_of_eq {B C : WeierstrassCurve.Affine R}
    [B.IsElliptic] [C.IsElliptic] (e : B = C) (I : TraceFrobAction g M B B 1) :
    ∃ Q : TraceFrobAction g M B C 1, Q.matrix = 1 := by
  subst C
  exact ⟨I,I.matrix_id⟩

set_option maxHeartbeats 4000000 in
theorem TraceFrobAction.matrix_residue
    {A W : WeierstrassCurve.Affine (DualNumber R)} [A.IsElliptic] [W.IsElliptic]
    (P : TraceFrobAction (splitPD g R) N A W 1)
    (e : A.map (traceDualResidue R) = W.map (traceDualResidue R))
    (I : TraceFrobAction g M (A.map (traceDualResidue R)) (A.map (traceDualResidue R)) 1) :
    P.matrix = traceTransportDual 1 (P.matrix.map TrivSqZeroExt.snd) := by
  letI : Algebra (DualNumber R) R := (traceDualResidue R).toAlgebra
  obtain ⟨Q,hQ⟩ := TraceFrobAction.matrix_of_eq e I
  have h : P.matrix.map (traceDualResidue R) = 1 :=
    (TraceFrobAction.matrix_scalar (R := DualNumber R) (S := R)
      (trace_dual_residue_pd g) P Q).trans hQ
  apply Matrix.ext
  intro i j
  apply TrivSqZeroExt.ext
  · exact congrArg (fun X : Matrix (Fin 2) (Fin 2) R => X i j) h
  · rfl

end Q484.Crystal
