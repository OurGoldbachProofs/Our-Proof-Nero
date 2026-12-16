import Q484.Crystal.TraceSep
import Q484.Crystal.TraceFormulaCompose

namespace Q484.Crystal
open WeierstrassCurve.Affine
variable {L : Type*} [Field L] [DecidableEq L]
    {V W : WeierstrassCurve.Affine L} [V.IsElliptic] [W.IsElliptic]
    [DecidableEq V.FunctionField] {d : ℕ}

theorem TraceSep.eval (A : TraceAtlas V) (h : TraceSep V W d) :
    ∃ (φ : V.Point →+ W.Point) (f : W.FunctionField →ₐ[L] V.FunctionField),
      Finite φ.ker ∧ Nat.card φ.ker = d ∧ tracePullEval A φ f ∧
      (letI := f.toRingHom.toAlgebra;
       Algebra.IsSeparable W.FunctionField V.FunctionField ∧
       Field.finSepDegree W.FunctionField V.FunctionField = Nat.card φ.ker) := by
  cases h with
  | mk φ card f sep fiber P Q generic formula =>
    refine ⟨φ,f,inferInstance,card,trace_formula_eval A φ f P Q generic formula,sep,?_⟩
    letI := f.toRingHom.toAlgebra
    obtain ⟨q,hq,he⟩ := fiber
    exact he.symm.trans (trace_fiber_card φ q hq)

theorem trace_fiber_witness {P Q L M U : Type*} [AddGroup P] [AddGroup Q]
    [Field L] [Field M] [Field U] [Algebra L M] [Algebra L U]
    (φ : P →+ Q) (f : M →ₐ[L] U)
    (h : letI := f.toRingHom.toAlgebra; Field.finSepDegree M U = Nat.card φ.ker) :
    letI := f.toRingHom.toAlgebra;
    ∃ q : Q, (φ ⁻¹' ({q} : Set Q)).Nonempty ∧
      Nat.card (φ ⁻¹' ({q} : Set Q)) = Field.finSepDegree M U := by
  letI := f.toRingHom.toAlgebra
  have h0 : (φ ⁻¹' ({0} : Set Q)).Nonempty := ⟨0,map_zero φ⟩
  exact ⟨0,h0,(trace_fiber_card φ 0 h0).trans h.symm⟩

end Q484.Crystal
