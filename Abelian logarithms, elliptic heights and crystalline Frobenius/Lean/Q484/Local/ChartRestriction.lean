import Q484.Local.ChartBridge

open CategoryTheory AlgebraicGeometry Q484.Geometry

namespace Q484.Local

attribute [local instance] chartAlgebra

variable {K : Type*} [NormedField K] {ρ σ : Type*} [Fintype ρ] [Fintype σ]
    {X Y : Over (Spec (.of K))} {e : fieldSource K ⟶ X} {d : fieldSource K ⟶ Y}
    (C : RegularChart X e ρ) (D : RegularChart Y d σ)
    (f : X ⟶ Y) (h : C.U ≤ f.left ⁻¹ᵁ D.U)

include h in
theorem chart_pull_constants (a : K) :
    f.left.appLE D.U C.U h (chartConstants D a) = chartConstants C a := by
  have hc : Y.hom.appLE ⊤ D.U (by simp) ≫ f.left.appLE D.U C.U h =
      X.hom.appLE ⊤ C.U (by simp) := by
    refine (Scheme.Hom.appLE_comp_appLE f.left Y.hom ⊤ D.U C.U (by simp) h).trans ?_
    rw [Over.w f]
  exact congrArg (fun g : Γ(Spec (.of K), ⊤) ⟶ Γ(X.left, C.U) =>
    g ((Scheme.ΓSpecIso (.of K)).inv a)) hc

/-- Pullback of sections as a map over the base field. No affineness
is needed until converting a character back to a chart point. -/
noncomputable def chartRestriction : Γ(Y.left, D.U) →ₐ[K] Γ(X.left, C.U) where
  toRingHom := (f.left.appLE D.U C.U h).hom
  commutes' := chart_pull_constants C D f h

theorem chartEvaluation_restrict (x : fieldSource K ⟶ X) (hx : pointSupport X x ∈ C.U) :
    (chartEvaluation C x hx).comp (chartRestriction C D f h) =
      chartEvaluation D (x ≫ f) (h hx) := by
  have he : ⊤ ≤ x.left ⁻¹ᵁ C.U := by
    intro y _
    change x.left y ∈ C.U
    rw [show y = (⊥ : PrimeSpectrum K) from Subsingleton.elim (α := PrimeSpectrum K) _ _]
    exact hx
  apply AlgHom.ext
  intro s
  exact congrArg (fun g : Γ(Y.left, D.U) ⟶ Γ(Spec (.of K), ⊤) =>
    (Scheme.ΓSpecIso (.of K)).hom (g s))
    (Scheme.Hom.appLE_comp_appLE x.left f.left D.U C.U ⊤ h he)

end Q484.Local
