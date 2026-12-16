import Q484.Local.SchemeFlow
import Q484.Local.ChartCharacters

open CategoryTheory AlgebraicGeometry Q484.Geometry

namespace Q484.Local

attribute [local instance] chartAlgebra

set_option backward.isDefEq.respectTransparency false in
theorem chartEvaluation_injective {K : Type*} [NormedField K]
    {ρ : Type*} [Fintype ρ] {A : Over (Spec (.of K))} {e : fieldSource K ⟶ A}
    (C : RegularChart A e ρ) (hU : IsAffineOpen C.U) :
    Function.Injective (fun x : {x : fieldSource K ⟶ A // pointSupport A x ∈ C.U} =>
      chartEvaluation C x.1 x.2) := by
  have recover (x : fieldSource K ⟶ A) (hx : pointSupport A x ∈ C.U) :
      Spec.map (CommRingCat.ofHom (chartEvaluation C x hx).toRingHom) ≫ hU.fromSpec =
        x.left := by
    let f : Spec (.of K) ⟶ A.left := x.left
    have he : ⊤ ≤ f ⁻¹ᵁ C.U := by
      intro y _
      change f y ∈ C.U
      rw [show y = (⊥ : PrimeSpectrum K) from Subsingleton.elim _ _]
      exact hx
    change Spec.map (f.appLE C.U ⊤ he ≫ (Scheme.ΓSpecIso (.of K)).hom) ≫ hU.fromSpec = f
    rw [Spec.map_comp, Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec f hU
      (isAffineOpen_top _) he, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv,
      ← Spec.map_comp_assoc, Iso.inv_hom_id, Spec.map_id, Category.id_comp]
  intro x y h
  change chartEvaluation C x.val x.property = chartEvaluation C y.val y.property at h
  apply Subtype.ext
  apply Over.OverMorphism.ext
  exact (recover x.val x.property).symm.trans
    ((congrArg (fun g : Γ(A.left, C.U) →ₐ[K] K =>
      Spec.map (CommRingCat.ofHom g.toRingHom) ≫ hU.fromSpec) h).trans
      (recover y.val y.property))

/-- On an affine chart each bounded series character is represented by
a unique rational point. The same point works for every second step. -/
theorem regularPointFlow (p : ℕ) [Fact p.Prime]
    {K : Type*} [NormedField K] [CompleteSpace K] [CharZero K] [NormedAlgebra ℚ_[p] K]
    {ρ : Type*} [Fintype ρ] {A : Over (Spec (.of K))} {e : fieldSource K ⟶ A}
    (C : RegularChart A e ρ) (hU : IsAffineOpen C.U)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (w : ρ → ℝ) (hw : ∀ i, 0 < w i)
    (gen : ∀ f : Γ(A.left, C.U), ∃ P : MvPolynomial ρ K, MvPolynomial.aeval C.coord P = f)
    (D : Γ(A.left, C.U) →+ Γ(A.left, C.U))
    (constants : ∀ a : K, D (chartConstants C a) = 0)
    (leib : ∀ a b, D (a * b) = D a * b + a * D b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (t : fieldSource K ⟶ A) (ht : pointSupport A t ∈ C.U),
      (∀ i, ‖C.evalK t ht i‖ ≤ w i) → ∀ y : K, ‖y‖ < δ →
      ∃! u : {u : fieldSource K ⟶ A // pointSupport A u ∈ C.U},
        (∀ i, ‖C.evalK u.val u.property i‖ ≤ w i) ∧
        (∀ f, chartEvaluation C u.val u.property f =
          ∑' n : ℕ, chartEvaluation C t ht (D^[n] f) * (n.factorial : K)⁻¹ * y ^ n) ∧
        ∀ x : K, ‖x‖ < δ → ∀ f,
          (∑' n : ℕ, chartEvaluation C u.val u.property (D^[n] f) *
            (n.factorial : K)⁻¹ * x ^ n) =
          ∑' n : ℕ, chartEvaluation C t ht (D^[n] f) *
            (n.factorial : K)⁻¹ * (x+y) ^ n := by
  obtain ⟨δ, hd, flow⟩ := regularChartFlow p C ultra w hw gen D constants leib
  refine ⟨δ, hd, fun t ht hb y hy => ?_⟩
  obtain ⟨g, hg, eg, _⟩ := flow t ht hb 0 y (by simpa using hd) hy
  obtain ⟨u, hu⟩ := chartEvaluation_surjective C hU g
  change chartEvaluation C u.val u.property = g at hu
  subst g
  refine ⟨u, ⟨hg, eg, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨g, _, he, comp⟩ := flow t ht hb x y hx hy
    have eq : g = chartEvaluation C u.val u.property :=
      AlgHom.ext fun f => (he f).trans (eg f).symm
    subst g
    exact comp
  · intro v hv
    apply chartEvaluation_injective C hU
    exact AlgHom.ext fun f => (hv.2.1 f).trans (eg f).symm

end Q484.Local
