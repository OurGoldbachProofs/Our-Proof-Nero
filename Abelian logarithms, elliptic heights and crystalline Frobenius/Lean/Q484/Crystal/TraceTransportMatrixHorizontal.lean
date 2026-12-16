import Q484.Crystal.TraceTransportMatrixLift
import Q484.Crystal.TraceTransportMatrixSquare
import Q484.Crystal.TraceTransportMatrixResidue
import Q484.Crystal.TraceTransportDualAction

namespace Q484.Crystal
open TrivSqZeroExt
universe u
variable {R : Type u} [CommRing R] [Nontrivial R] {p n N r : ℕ}
  {g : DividedPowers (Ideal.span {(p:R)})}
set_option maxHeartbeats 6500000

theorem trace_matrix_residue_one {A W : WeierstrassCurve.Affine (DualNumber R)}
    [A.IsElliptic] [W.IsElliptic] (hp : p.Prime) (hn : (p:R)^n = 0)
    (P : TraceFrobAction (splitPD g R) N A W 1)
    (e : A.map (traceDualResidue R) = W.map (traceDualResidue R)) :
    P.matrix = traceTransportDual 1 (P.matrix.map TrivSqZeroExt.snd) := by
  let B := A.map (traceDualResidue R)
  have hh (x : R) : x-x^(p^0) ∈ Ideal.span {(p:R)} := by simp
  have hi := trace_transport_action_exists B B hp hn g 0
    (hh B.a₁) (hh B.a₂) (hh B.a₃) (hh B.a₄) (hh B.a₆)
  rw [pow_zero] at hi
  exact TraceFrobAction.matrix_residue P e hi.some

theorem trace_matrix_horizontal {A W : WeierstrassCurve.Affine R} [A.IsElliptic] [W.IsElliptic]
    (hp : p.Prime) (hn : (p:R)^n = 0) (v : R →+* DualNumber R)
    (hv : ∀ x, (v x).fst = x) (pd : g.IsDPMorphism (splitPD g R) v)
    (P : TraceFrobAction g N A W (p^r))
    (Fδ : TraceFrobAction (splitPD g R) (p^n) (A.map v) (W.map v) (p^r))
    (F₀ : TraceFrobAction (splitPD g R) (p^n) (A.map (algebraMap R (DualNumber R)))
      (W.map (algebraMap R (DualNumber R))) (p^r))
    (MA : TraceFrobAction (splitPD g R) (p^n) (A.map (algebraMap R (DualNumber R))) (A.map v) 1)
    (MW : TraceFrobAction (splitPD g R) (p^n) (W.map (algebraMap R (DualNumber R))) (W.map v) 1)
    (H : TraceFrobAction (splitPD g R) (p^n) (A.map (algebraMap R (DualNumber R)))
      (W.map v) (p^r)) :
    P.matrix.map (fun x => (v x).snd) = MW.matrix.map TrivSqZeroExt.snd * P.matrix -
      P.matrix * MA.matrix.map TrivSqZeroExt.snd := by
  have base : (traceDualResidue R).comp v = RingHom.id R := RingHom.ext hv
  have eq (B : WeierstrassCurve.Affine R) :
      (B.map (algebraMap R (DualNumber R))).map (traceDualResidue R) =
        (B.map v).map (traceDualResidue R) :=
    (trace_dual_residue_curve_inl B).trans (trace_dual_residue_curve B v base).symm
  apply (trace_transport_dual_map_iff _ _ _ v hv).mp
  rw [TraceFrobAction.matrix_map pd P Fδ,
      TraceFrobAction.matrix_map (splitPD_inl g) P F₀,
      ← trace_matrix_residue_one hp hn MA (eq A),
      ← trace_matrix_residue_one hp hn MW (eq W)]
  exact TraceFrobAction.matrix_square Fδ F₀ MA MW H

end Q484.Crystal
