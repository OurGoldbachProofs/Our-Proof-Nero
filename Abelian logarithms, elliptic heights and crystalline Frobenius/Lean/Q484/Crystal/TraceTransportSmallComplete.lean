import Q484.Crystal.TraceTransportSmallMatrix
import Q484.Crystal.TraceTransportCompleteHorizontal

namespace Q484.Crystal
open TrivSqZeroExt
universe u
variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [IsAdicComplete (Ideal.span {(p:R)}) R]
set_option maxHeartbeats 8000000
local notation "J" => Ideal.span {(p:R)}

theorem trace_transport_small_complete (A : WeierstrassCurve.Affine R) [A.IsElliptic]
    (hu : ¬ IsUnit (p:R)) (d : Derivation ℤ_[p] R R)
    (P : TraceSmallAction DualNumber.eps
      (A.map (algebraMap R (DualNumber R))) (A.map (splitGraph d))) :
    P.matrix = traceTransportDual 1 (traceCompleteConnection A hu d) := by
  have lvl (n : ℕ) : P.matrix.map (traceDualMap (Ideal.Quotient.mk (J^(n+1)))) =
      traceTransportDual 1 (traceLevelConnection A hu d n) := by
    letI := trace_transport_matrix_nontrivial hu n
    let f := Ideal.Quotient.mk (J^(n+1))
    let δ := Classical.choose (trace_transport_matrix_derivation p d n)
    have comm : (traceDualMap f).comp (splitGraph d) = (splitGraph δ).comp f := by
      apply RingHom.ext
      intro x
      exact TrivSqZeroExt.ext rfl
        (Classical.choose_spec (trace_transport_matrix_derivation p d n) x).symm
    let B := A.map f
    let Q := traceTransportVariation B (trace_transport_matrix_nil R p n) δ
    have e := TraceSmallAction.variation_map (A := A) comm rfl P Q
    refine e.trans (trace_matrix_residue_one (Fact.out : p.Prime)
      (trace_transport_matrix_nil R p n) Q ?_)
    exact (trace_dual_residue_curve_inl B).trans (trace_dual_residue_curve_graph B δ).symm
  apply Matrix.ext
  intro i j
  have eq (n : ℕ) :
      traceDualMap (Ideal.Quotient.mk (J^(n+1))) (P.matrix i j) =
        traceDualMap (Ideal.Quotient.mk (J^(n+1)))
          (traceTransportDual 1 (traceCompleteConnection A hu d) i j) := by
    refine (congrArg (fun M => M i j) (lvl n)).trans ?_
    rw [← trace_complete_connection_reduce A hu d n]
    apply TrivSqZeroExt.ext
    · change (1 : Matrix (Fin 2) (Fin 2) (R ⧸ J^(n+1))) i j =
        Ideal.Quotient.mk (J^(n+1)) ((1 : Matrix (Fin 2) (Fin 2) R) i j)
      by_cases hij : i = j <;> simp [Matrix.one_apply,hij]
    · rfl
  have sep (x y : R) (h : ∀ n : ℕ,
      Ideal.Quotient.mk (J^(n+1)) x = Ideal.Quotient.mk (J^(n+1)) y) : x = y := by
    have e : (fun _ : Unit => x) = fun _ => y := by
      apply IsHausdorff.funext' J
      intro n _
      apply Ideal.Quotient.eq.mpr
      exact Ideal.pow_le_pow_right n.le_succ (Ideal.Quotient.eq.mp (h n))
    exact congrFun e ()
  exact TrivSqZeroExt.ext (sep _ _ fun n => congrArg TrivSqZeroExt.fst (eq n))
    (sep _ _ fun n => congrArg TrivSqZeroExt.snd (eq n))

end Q484.Crystal

