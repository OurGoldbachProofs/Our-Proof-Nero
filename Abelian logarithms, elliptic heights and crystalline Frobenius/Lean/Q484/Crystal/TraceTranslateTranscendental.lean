import Q484.Crystal.TraceKernelShift

namespace Q484.Crystal
open WeierstrassCurve WeierstrassCurve.Affine Polynomial

variable {L U : Type*} [Field L] [Field U] [Algebra L U]

theorem trace_kernel_point_add [DecidableEq L] [DecidableEq U]
    (V : WeierstrassCurve L) (P Q : V.toAffine.Point) :
    traceKernelPoint V U (P + Q) = traceKernelPoint V U P + traceKernelPoint V U Q := by
  let i := algebraMap L U
  cases P with
  | zero => cases Q <;> rfl
  | some x y h =>
    cases Q with
    | zero => rfl
    | some r s k =>
      by_cases e : x = r ∧ y = V.toAffine.negY r s
      · rw [Point.add_of_Y_eq e.1 e.2]
        simp only [traceKernelPoint]
        exact (Point.add_of_Y_eq (congrArg i e.1) (by rw [e.2, map_negY])).symm
      · have en : ¬ (i x = i r ∧ i y = (V.map i).toAffine.negY (i r) (i s)) := by
          rw [map_negY]
          exact fun a => e ⟨i.injective a.1, i.injective a.2⟩
        rw [Point.add_some e]
        simp only [traceKernelPoint]
        rw [Point.add_some en, Point.some.injEq]
        simp only [i, map_slope, map_addX, map_addY, and_self]

variable [IsAlgClosed L]

private theorem trace_constant_of_algebraic {z : U} (hz : IsAlgebraic L z) :
    ∃ a : L, algebraMap L U a = z := by
  have hal : Algebra.IsAlgebraic L (IntermediateField.adjoin L {z}) :=
    IntermediateField.isAlgebraic_adjoin_simple hz.isIntegral
  have hm : z ∈ IntermediateField.adjoin L {z} :=
    IntermediateField.subset_adjoin L _ (Set.mem_singleton _)
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (IntermediateField.adjoin L {z})] at hm
  exact IntermediateField.mem_bot.mp hm

theorem trace_kernel_point_of_algebraic (V : WeierstrassCurve L)
    (Q : (V.map (algebraMap L U)).toAffine.Point)
    (h : IsAlgebraic L (affineCoords (V.map (algebraMap L U)).toAffine Q false)) :
    ∃ P : V.toAffine.Point, traceKernelPoint V U P = Q := by
  cases Q with
  | zero => exact ⟨.zero, rfl⟩
  | some x y hp =>
    obtain ⟨a, rfl⟩ := trace_constant_of_algebraic (show IsAlgebraic L x from h)
    have he := hp.1
    rw [equation_iff] at he
    have hy : IsAlgebraic L y := by
      refine ⟨X^2 + (C (V.a₁*a+V.a₃)*X + C (-(a^3+V.a₂*a^2+V.a₄*a+V.a₆))),
        (monic_X_pow_add degree_linear_lt).ne_zero, ?_⟩
      simp only [map_add,map_mul,map_neg,map_pow,aeval_X,aeval_C]
      simp only [WeierstrassCurve.map] at he
      linear_combination he
    obtain ⟨b, rfl⟩ := trace_constant_of_algebraic hy
    exact ⟨.some a b ((V.toAffine.map_nonsingular (algebraMap L U).injective a b).mp hp), rfl⟩

theorem trace_translate_transcendental [DecidableEq U]
    (V : WeierstrassCurve L) [V.IsElliptic] (u v : U)
    (hp : Affine.Nonsingular (V.map (algebraMap L U)) u v)
    (hu : Transcendental L u) (P : V.toAffine.Point) :
    Transcendental L (affineCoords (V.map (algebraMap L U)).toAffine
      (Point.some u v hp + traceKernelPoint V U P) false) := by
  classical
  intro h
  obtain ⟨Q, hQ⟩ := trace_kernel_point_of_algebraic V _ h
  have e : traceKernelPoint V U (Q + -P) = Point.some u v hp := by
    rw [trace_kernel_point_add, hQ, add_assoc, ← trace_kernel_point_add, add_neg_cancel]
    exact add_zero _
  generalize Q + -P = R at e
  cases R with
  | zero => simp [traceKernelPoint] at e
  | some a b ha =>
    simp only [traceKernelPoint, Point.some.injEq] at e
    apply hu
    rw [← e.1]
    apply isAlgebraic_algebraMap

end Q484.Crystal
