import Q484.Crystal.TraceSepStep
import Q484.Crystal.TraceLinearEquiv

namespace Q484.Crystal
open WeierstrassCurve.Affine
variable {L : Type*} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    {V S W : WeierstrassCurve.Affine L} [V.IsElliptic] [S.IsElliptic] [W.IsElliptic]

theorem trace_sep_comp {a b : ℕ} (h : TraceSep V S a) (g : TraceSep S W b) :
    TraceSep V W (b*a) := by
  classical
  obtain ⟨A⟩ := trace_atlas V
  obtain ⟨B⟩ := trace_atlas S
  obtain ⟨φ,f,hφ,cφ,ef,df⟩ := h.eval A
  obtain ⟨ψ,q,hψ,cψ,eq,dq⟩ := g.eval B
  have surj := trace_surjective A B φ f ef
  have ev := trace_formula_compose A B φ ψ f q ef eq
  have d := trace_degree_comp φ ψ surj f q df dq
  rw [← cφ,← cψ,← trace_kernel_comp_card φ ψ surj]
  exact trace_sep_of_eval A _ _ ev d

theorem trace_equiv_degree {M U : Type*} [Field M] [Field U] [Algebra L M] [Algebra L U]
    (f : M ≃ₐ[L] U) :
    letI := f.toAlgHom.toRingHom.toAlgebra;
    Algebra.IsSeparable M U ∧ Field.finSepDegree M U = 1 := by
  letI := f.toAlgHom.toRingHom.toAlgebra
  have surj : Function.Surjective (algebraMap M U) := f.surjective
  haveI : Algebra.IsSeparable M U := by
    constructor
    intro x
    obtain ⟨y,rfl⟩ := surj x
    exact mem_separableClosure_iff.mp ((separableClosure M U).algebraMap_mem y)
  let e := LinearEquiv.ofBijective (Algebra.linearMap M U)
    ⟨(algebraMap M U).injective,surj⟩
  exact ⟨inferInstance, by rw [Field.finSepDegree_eq_finrank_of_isSeparable,
    ← e.finrank_eq,Module.finrank_self]⟩

theorem trace_sep_equiv (e : V.Point ≃+ W.Point) (he : traceLinearCoords e)
    (hi : traceLinearCoords e.symm) : TraceSep V W 1 := by
  classical
  obtain ⟨A⟩ := trace_atlas V
  obtain ⟨B⟩ := trace_atlas W
  obtain ⟨f,hf,_⟩ := trace_linear_equiv A B e he hi
  rw [← trace_equiv_kernel e]
  exact trace_sep_of_eval A e.toAddMonoidHom f.toAlgHom hf
    ⟨(trace_equiv_degree f).1,(trace_equiv_degree f).2.trans (trace_equiv_kernel e).symm⟩

end Q484.Crystal
