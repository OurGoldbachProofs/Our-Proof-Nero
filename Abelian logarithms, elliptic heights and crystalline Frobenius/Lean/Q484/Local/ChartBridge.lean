import Q484.Geometry.Chart
import Q484.Local.Projective
import Q484.Local.GeneratedRadius

open CategoryTheory AlgebraicGeometry Q484.Geometry

namespace Q484.Local

variable {K : Type*} [NormedField K] {ρ : Type*} [Fintype ρ]
    {A : Over (Spec (.of K))} {e : fieldSource K ⟶ A}
    (C : RegularChart A e ρ) (x : fieldSource K ⟶ A) (hx : pointSupport A x ∈ C.U)

/-- Polynomial identities of sections specialize along the actual scheme
point. Coefficients are lifted through a map of constants whose values at
the point are the given scalars. -/
theorem sectionValue_polynomial (constants : K →+* Γ(A.left, C.U))
    (hconst : ∀ a, sectionValue C.U (constants a) x.left hx = a)
    (P : MvPolynomial ρ K) :
    sectionValue C.U (MvPolynomial.eval₂Hom constants C.coord P) x.left hx =
      MvPolynomial.eval (C.evalK x hx) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval_C]
    exact hconst a
  | add p q hp hq =>
    rw [map_add, map_add]
    unfold sectionValue at hp hq ⊢
    rw [map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X]
    unfold sectionValue at hp ⊢
    rw [map_mul, map_mul, hp]; rfl

/-- §3.2, fixed generators on a common affine chart. The only size inputs
are the coordinate bounds, and the representative is an identity in Γ. -/
theorem regular_chart_section_bound (constants : K →+* Γ(A.left, C.U))
    (hconst : ∀ a, sectionValue C.U (constants a) x.left hx = a)
    (s : Γ(A.left, C.U)) (P : MvPolynomial ρ K)
    (hs : s = MvPolynomial.eval₂Hom constants C.coord P)
    (B : ρ → ℝ) (hb : ∀ i, ‖C.evalK x hx i‖ ≤ B i) :
    ‖sectionValue C.U s x.left hx‖ ≤ chartBound P B := by
  rw [hs, sectionValue_polynomial C x hx constants hconst P]
  exact chart_eval_bound P _ _ hb

noncomputable section

def chartConstants : K →+* Γ(A.left, C.U) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ A.hom.appLE ⊤ C.U (by simp)).hom

abbrev chartAlgebra : Algebra K Γ(A.left, C.U) := (chartConstants C).toAlgebra

attribute [local instance] chartAlgebra

theorem chartConstants_value (a : K) :
    sectionValue C.U (chartConstants C a) x.left hx = a := by
  have he : ⊤ ≤ x.left ⁻¹ᵁ C.U := by
    intro y _
    change x.left y ∈ C.U
    have hy : y = (⊥ : PrimeSpectrum K) := Subsingleton.elim (α := PrimeSpectrum K) _ _
    rw [hy]
    exact hx
  have hw : x.left ≫ A.hom = 𝟙 (Spec (.of K)) := Over.w x
  have h : A.hom.appLE ⊤ C.U (by simp) ≫ x.left.appLE C.U ⊤ he =
      𝟙 (Γ(Spec (.of K), ⊤)) := by
    refine (Scheme.Hom.appLE_comp_appLE x.left A.hom ⊤ C.U ⊤ (by simp) he).trans ?_
    rw [hw]
    simp [Scheme.Hom.appLE]
    exact (Spec (.of K)).presheaf.map_id (Opposite.op ⊤)
  have ht : (Scheme.ΓSpecIso (.of K)).inv ≫
      (A.hom.appLE ⊤ C.U (by simp) ≫ x.left.appLE C.U ⊤ he) ≫
      (Scheme.ΓSpecIso (.of K)).hom = 𝟙 _ := by rw [h]; simp
  exact congrArg (fun f : CommRingCat.of K ⟶ CommRingCat.of K => f a) ht

def chartEvaluation : Γ(A.left, C.U) →ₐ[K] K where
  toFun s := sectionValue C.U s x.left hx
  map_add' a b := by unfold sectionValue; rw [map_add, map_add]
  map_mul' a b := by unfold sectionValue; rw [map_mul, map_mul]
  map_one' := by unfold sectionValue; rw [map_one, map_one]
  map_zero' := by unfold sectionValue; rw [map_zero, map_zero]
  commutes' := chartConstants_value C x hx

theorem regularChartRadius (p : ℕ) [Fact p.Prime]
    [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (w : ρ → ℝ) (hw : ∀ i, 0 < w i)
    (gen : ∀ f : Γ(A.left, C.U), ∃ P : MvPolynomial ρ K, MvPolynomial.aeval C.coord P = f)
    (D : Γ(A.left, C.U) →+ Γ(A.left, C.U))
    (constants : ∀ a : K, D (chartConstants C a) = 0)
    (leibniz : ∀ a b, D (a * b) = D a * b + a * D b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : Γ(A.left, C.U), ∃ s : ℝ,
      ∀ (y : fieldSource K ⟶ A) (hy : pointSupport A y ∈ C.U),
      (∀ i, ‖C.evalK y hy i‖ ≤ w i) → ∀ z : K, ‖z‖ < δ →
        Summable (fun n : ℕ => sectionValue C.U (D^[n] f) y.left hy *
          (n.factorial : K)⁻¹ * z ^ n) ∧
        ∀ n : ℕ, ‖sectionValue C.U (D^[n] f) y.left hy * (n.factorial : K)⁻¹‖ *
          δ ^ n ≤ s := by
  obtain ⟨δ, hd, h⟩ := generatedChartRadius p ultra C.coord w hw gen D constants leibniz
  refine ⟨δ, hd, fun f => ?_⟩
  obtain ⟨s, hs⟩ := h f
  exact ⟨s, fun y hy => hs (chartEvaluation C y hy)⟩

end
end Q484.Local
