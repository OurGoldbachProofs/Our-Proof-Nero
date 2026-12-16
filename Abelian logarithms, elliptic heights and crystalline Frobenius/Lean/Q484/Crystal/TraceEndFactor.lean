import Q484.Crystal.TracePullFactor
import Q484.Crystal.TraceSepCompose

namespace Q484.Crystal
open WeierstrassCurve.Affine
variable {L : Type*} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    {V S : WeierstrassCurve.Affine L} [V.IsElliptic] [S.IsElliptic]
    [DecidableEq V.FunctionField] [DecidableEq S.FunctionField]

set_option maxHeartbeats 1200000 in
theorem trace_end_factor (p : ℕ) (A : TraceAtlas V) (B : TraceAtlas S)
    (π : V.Point →+ S.Point) [Finite π.ker]
    (pull : S.FunctionField →ₐ[L] V.FunctionField)
    (degree : letI := pull.toRingHom.toAlgebra;
      Algebra.IsSeparable S.FunctionField V.FunctionField ∧
      Field.finSepDegree S.FunctionField V.FunctionField = Nat.card π.ker)
    (ev : tracePullEval A π pull)
    (F : S.Point ≃+ V.Point) (fp : V.FunctionField →ₐ[L] S.FunctionField)
    (frobenius : tracePullEval B F.toAddMonoidHom fp) (fv : ∀ P, F (π P) = p • P)
    (insep : ∀ ψ : V.FunctionField →ₐ[L] S.FunctionField,
      (letI := ψ.toRingHom.toAlgebra; ¬ Algebra.IsSeparable V.FunctionField S.FunctionField) →
      ∃ g, fp.comp g = ψ)
    (fiber : ∀ (δ : S.Point →+ V.Point) (ψ : V.FunctionField →ₐ[L] S.FunctionField),
      tracePullEval B δ ψ → (letI := ψ.toRingHom.toAlgebra;
      Algebra.IsSeparable V.FunctionField S.FunctionField →
      Field.finSepDegree V.FunctionField S.FunctionField = Nat.card δ.ker))
    (φ : V.Point →+ V.Point) [Finite φ.ker] (kill : ∀ P, p • P = 0 → φ P = 0)
    (f : V.FunctionField →ₐ[L] V.FunctionField) (ef : tracePullEval A φ f) :
    (∃ e : ℕ, 0 < e ∧ TraceSep S V e) ∨
    ∃ (y : V.Point →+ V.Point) (g : V.FunctionField →ₐ[L] V.FunctionField),
      tracePullEval A y g ∧ φ = p • y := by
  have hkill (P) (h : π P = 0) : φ P = 0 :=
    kill P (by rw [← fv,h,map_zero])
  obtain ⟨δ,ψ,hd,_,eψ⟩ := A.pull_factor B A π (trace_surjective A B π pull ev)
    pull degree ev φ hkill f ef
  by_cases hs : (letI := ψ.toRingHom.toAlgebra; Algebra.IsSeparable V.FunctionField S.FunctionField)
  · have h := fiber δ ψ eψ hs
    haveI := trace_finite_kernel_of_degree S δ ψ ⟨hs,h⟩
    exact Or.inl ⟨_,Nat.card_pos,trace_sep_of_eval B δ ψ eψ ⟨hs,h⟩⟩
  obtain ⟨g,hg⟩ := insep ψ hs
  let y := δ.comp F.symm.toAddMonoidHom
  have hy : y.comp F.toAddMonoidHom = δ := by ext P; simp [y]
  haveI : Finite F.toAddMonoidHom.ker :=
    Nat.finite_of_card_ne_zero (by rw [trace_equiv_kernel]; decide)
  refine Or.inr ⟨y,g,B.factor_eval A F.toAddMonoidHom F.surjective fp frobenius
    δ ψ eψ y g hy hg,?_⟩
  rw [← hd,← hy]
  ext P
  change y (F (π P)) = p • y P
  rw [fv,map_nsmul]

end Q484.Crystal
