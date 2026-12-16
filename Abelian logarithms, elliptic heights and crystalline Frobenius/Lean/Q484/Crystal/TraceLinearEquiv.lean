import Q484.Crystal.TraceFormulaCompose

namespace Q484.Crystal
open Filter MvPolynomial WeierstrassCurve.Affine

variable {L : Type*} [Field L] [DecidableEq L]
  {V W : WeierstrassCurve.Affine L} [V.IsElliptic] [W.IsElliptic]
  [DecidableEq V.FunctionField] [DecidableEq W.FunctionField]

theorem trace_equiv_kernel (e : V.Point ≃+ W.Point) :
    Nat.card e.toAddMonoidHom.ker = 1 := by
  haveI : Subsingleton e.toAddMonoidHom.ker := by
    constructor
    intro a b
    apply Subtype.ext
    apply e.injective
    exact (show e a.val = 0 from a.property).trans (show e b.val = 0 from b.property).symm
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

def traceLinearCoords (e : V.Point ≃+ W.Point) : Prop :=
  ∃ a b c d t : L, ∀ p : V.Point, p ≠ 0 →
    affineCoords W (e p) false = a * affineCoords V p false + b ∧
    affineCoords W (e p) true = c * affineCoords V p true + d * affineCoords V p false + t

variable [IsAlgClosed L] [Infinite L]

theorem trace_linear_pull (A : TraceAtlas V) (B : TraceAtlas W)
    (e : V.Point ≃+ W.Point) (he : traceLinearCoords e) :
    ∃ f : W.FunctionField →ₐ[L] V.FunctionField, tracePullEval A e.toAddMonoidHom f := by
  haveI : Finite e.toAddMonoidHom.ker := Nat.finite_of_card_ne_zero
    (by rw [trace_equiv_kernel]; decide)
  obtain ⟨a,b,c,d,t,h⟩ := he
  let P : MvPolynomial Bool L := C a * X false + C b
  let Q : MvPolynomial Bool L := C c * X true + C d * X false + C t
  have evalxy : ∀ᶠ p in cofinite,
      (A.F p (aeval (traceFormulaCoords V) P)).coeff 0 = affineCoords W (e p) false ∧
      (A.F p (aeval (traceFormulaCoords V) Q)).coeff 0 = affineCoords W (e p) true := by
    filter_upwards [trace_polynomial_formula A P, trace_polynomial_formula A Q,
      show ∀ᶠ p : V.Point in cofinite, p ≠ 0 from eventually_cofinite.mpr (by simp)]
      with p hp hq hn
    rw [hp,hq,(h p hn).1,(h p hn).2]
    simp [P,Q]
  obtain ⟨f,hx,hy,_⟩ := trace_rational_pullback A B e.toAddMonoidHom _ _ evalxy
  refine ⟨f,?_⟩
  unfold tracePullEval
  rw [hx,hy]
  exact evalxy

private theorem trace_linear_inverse (A : TraceAtlas V) (B : TraceAtlas W)
    (e : V.Point ≃+ W.Point) (f : W.FunctionField →ₐ[L] V.FunctionField)
    (g : V.FunctionField →ₐ[L] W.FunctionField)
    (hf : tracePullEval A e.toAddMonoidHom f) (hg : tracePullEval B e.symm.toAddMonoidHom g) :
    f.comp g = AlgHom.id L V.FunctionField := by
  haveI : Infinite V.Point := infinite_affine_points V
  haveI : Finite e.toAddMonoidHom.ker := Nat.finite_of_card_ne_zero
    (by rw [trace_equiv_kernel]; decide)
  apply trace_formula_unique A _ _ _ (trace_formula_compose A B _ _ _ _ hf hg)
  unfold tracePullEval
  simpa using trace_atlas_eval A

theorem trace_linear_equiv (A : TraceAtlas V) (B : TraceAtlas W)
    (e : V.Point ≃+ W.Point) (he : traceLinearCoords e) (hi : traceLinearCoords e.symm) :
    ∃ f : W.FunctionField ≃ₐ[L] V.FunctionField,
      tracePullEval A e.toAddMonoidHom f.toAlgHom ∧
      tracePullEval B e.symm.toAddMonoidHom f.symm.toAlgHom := by
  obtain ⟨f,hf⟩ := trace_linear_pull A B e he
  obtain ⟨g,hg⟩ := trace_linear_pull B A e.symm hi
  exact ⟨AlgEquiv.ofAlgHom f g (trace_linear_inverse A B e f g hf hg)
    (trace_linear_inverse B A e.symm g f hg hf),hf,hg⟩

end Q484.Crystal
