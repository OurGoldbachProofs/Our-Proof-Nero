import Q484.Crystal.TraceGeometricScalar

namespace Q484.Crystal
open Filter MvPolynomial WeierstrassCurve.Affine
variable {L O : Type*} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    [Ring O] {V W : WeierstrassCurve.Affine L} [V.IsElliptic] [W.IsElliptic]

def TraceRationalMap (φ : V.Point →+ W.Point) : Prop :=
  ∃ P Q : Bool → MvPolynomial Bool L,
    ∀ᶠ p in cofinite, ∀ b, eval (affineCoords V p) (Q b) ≠ 0 ∧
      eval (affineCoords V p) (P b) / eval (affineCoords V p) (Q b) =
        affineCoords W (φ p) b

theorem trace_rational_map_iff [DecidableEq V.FunctionField] [DecidableEq W.FunctionField]
    (A : TraceAtlas V) (B : TraceAtlas W) (φ : V.Point →+ W.Point) [Finite φ.ker] :
    TraceRationalMap φ ↔
      ∃ f : W.FunctionField →ₐ[L] V.FunctionField, tracePullEval A φ f := by
  constructor
  · rintro ⟨P,Q,h⟩
    let z := fun b => aeval (traceFormulaCoords V) (P b) / aeval (traceFormulaCoords V) (Q b)
    have ev (b : Bool) : ∀ᶠ p in cofinite,
        (A.F p (z b)).coeff 0 = affineCoords W (φ p) b := by
      filter_upwards [h,trace_rational_formula A (P b) (Q b)] with p hp he
      exact (he (hp b).1).trans (hp b).2
    obtain ⟨f,hx,hy,_⟩ := trace_rational_pullback A B φ _ _ ((ev false).and (ev true))
    refine ⟨f,?_⟩
    unfold tracePullEval
    rw [hx,hy]
    exact (ev false).and (ev true)
  · rintro ⟨f,hf⟩
    obtain ⟨P,Q,_,he⟩ := trace_formula_exists A φ f hf
    exact ⟨P,Q,he⟩

theorem trace_end_law_of_rational (ρ : O →+* AddMonoid.End V.Point)
    (faithful : Function.Injective ρ)
    (finite : ∀ x, x ≠ 0 → Finite (ρ x).ker)
    (image : ∀ φ : V.Point →+ V.Point, TraceRationalMap φ ↔ ∃ z, ρ z = φ) :
    TraceEndLaw V ρ := by
  refine ⟨faithful,?_⟩
  intro _ A
  constructor
  · intro x hx
    haveI := finite x hx
    exact ⟨inferInstance,(trace_rational_map_iff A A (ρ x)).mp ((image _).mpr ⟨x,rfl⟩)⟩
  · intro y g h
    obtain ⟨P,Q,_,he⟩ := trace_formula_exists A y g h
    exact (image _).mp ⟨P,Q,he⟩

theorem trace_fiber_law_of_generic
    (genericFiber : ∀ (φ : V.Point →+ W.Point) (f : W.FunctionField →ₐ[L] V.FunctionField)
      (P Q : Bool → MvPolynomial Bool L),
      (∀ b, f (traceFormulaCoords W b) =
        aeval (traceFormulaCoords V) (P b) / aeval (traceFormulaCoords V) (Q b)) →
      (∀ᶠ p in cofinite, ∀ b, eval (affineCoords V p) (Q b) ≠ 0 ∧
        eval (affineCoords V p) (P b) / eval (affineCoords V p) (Q b) =
          affineCoords W (φ p) b) →
      (letI := f.toRingHom.toAlgebra;
        ∃ q : W.Point, (φ ⁻¹' ({q} : Set W.Point)).Nonempty ∧
          Nat.card (φ ⁻¹' ({q} : Set W.Point)) = Field.finSepDegree W.FunctionField V.FunctionField)) :
    TraceFiberLaw V W := by
  intro _ A φ f ev _
  obtain ⟨P,Q,hg,h⟩ := trace_formula_exists A φ f ev
  obtain ⟨q,hq,he⟩ := genericFiber φ f P Q hg h
  exact he.symm.trans (trace_fiber_card φ q hq)

end Q484.Crystal
