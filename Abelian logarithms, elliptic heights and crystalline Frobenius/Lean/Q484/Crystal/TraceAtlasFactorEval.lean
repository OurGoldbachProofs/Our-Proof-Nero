import Q484.Crystal.TraceAtlasFactor
import Q484.Crystal.TraceRationalPullback

namespace Q484.Crystal
open Filter

theorem trace_surjective_cofinite {P Q : Type*} (π : P → Q) (surj : Function.Surjective π)
    (p : Q → Prop) (h : ∀ᶠ x in cofinite, p (π x)) : ∀ᶠ y in cofinite, p y := by
  apply eventually_cofinite.mpr
  apply ((eventually_cofinite.mp h).image π).subset
  intro y hy
  obtain ⟨x,rfl⟩ := surj y
  exact ⟨x,hy,rfl⟩

set_option maxHeartbeats 900000 in
theorem TraceAtlas.factor_eval {L : Type*} [Field L] [DecidableEq L]
    {V S W : WeierstrassCurve.Affine L} [V.IsElliptic] [S.IsElliptic] [W.IsElliptic]
    [DecidableEq V.FunctionField] [DecidableEq S.FunctionField]
    (A : TraceAtlas V) (B : TraceAtlas S)
    (π : V.Point →+ S.Point) [Finite π.ker] (surj : Function.Surjective π)
    (pull : S.FunctionField →ₐ[L] V.FunctionField)
    (ev : ∀ᶠ p in cofinite,
      (A.F p (pull (traceGenericX S))).coeff 0 = affineCoords S (π p) false ∧
      (A.F p (pull (traceGenericY S))).coeff 0 = affineCoords S (π p) true)
    (φ : V.Point →+ W.Point) (f : W.FunctionField →ₐ[L] V.FunctionField)
    (ef : ∀ᶠ p in cofinite,
      (A.F p (f (traceGenericX W))).coeff 0 = affineCoords W (φ p) false ∧
      (A.F p (f (traceGenericY W))).coeff 0 = affineCoords W (φ p) true)
    (δ : S.Point →+ W.Point) (ψ : W.FunctionField →ₐ[L] S.FunctionField)
    (hd : δ.comp π = φ) (hp : pull.comp ψ = f) :
    ∀ᶠ q in cofinite,
      (B.F q (ψ (traceGenericX W))).coeff 0 = affineCoords W (δ q) false ∧
      (B.F q (ψ (traceGenericY W))).coeff 0 = affineCoords W (δ q) true := by
  subst φ
  subst f
  have h := ev.and ((trace_kernel_cofinite π).eventually (trace_atlas_eval B))
  have e := trace_germ_pullback A B π pull
    (h.mono fun _ a => a.1.1.trans a.2.1.symm) (h.mono fun _ a => a.1.2.trans a.2.2.symm)
  apply trace_surjective_cofinite π surj
  filter_upwards [ef, e (ψ (traceGenericX W)), e (ψ (traceGenericY W))] with p h₀ hx hy
  exact ⟨hx.symm.trans h₀.1,hy.symm.trans h₀.2⟩

end Q484.Crystal
