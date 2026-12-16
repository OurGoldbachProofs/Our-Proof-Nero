import Q484.Geometry.UniversalStatement
import Mathlib

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

private theorem appLE_square {X Z B Y : Scheme.{0}}
    (Δ : X ⟶ Z) (D : Z ⟶ Y) (s : X ⟶ B) (e : B ⟶ Y) (he : Δ ≫ D = s ≫ e)
    (U : X.Opens) (W : Z.Opens) (V : Y.Opens) (hΔ : U ≤ Δ ⁻¹ᵁ W)
    (hD : W ≤ D ⁻¹ᵁ V) (he' : ⊤ ≤ e ⁻¹ᵁ V) (a : Γ(Y,V)) :
    Δ.appLE W U hΔ (D.appLE V W hD a) = s.appLE ⊤ U (by simp) (e.appLE V ⊤ he' a) := by
  have hh : D.appLE V W hD ≫ Δ.appLE W U hΔ =
      e.appLE V ⊤ he' ≫ s.appLE ⊤ U (by simp) := by
    refine (Scheme.Hom.appLE_comp_appLE Δ D V W U hD hΔ).trans ?_
    refine Eq.trans ?_ (Scheme.Hom.appLE_comp_appLE s e V ⊤ U he' (by simp)).symm
    have transport (f g : X ⟶ Y) (h : f = g) (hf : U ≤ f ⁻¹ᵁ V) (hg : U ≤ g ⁻¹ᵁ V) :
        f.appLE V U hf = g.appLE V U hg := by subst g; rfl
    exact transport _ _ he _ _
  exact ConcreteCategory.congr_hom hh a

theorem diagonal_factor {F : Type} [Field F] (X : Over (Spec (.of F))) (U : X.left.Opens)
    (t : Γ(X.left, U)) {J : AbelianVariety F} (Y : VectorExtension J) {d : ℕ}
    (C : Y.parameters (Fin d)) (good : Y.goodParameters C)
    (Z : Scheme.{0}) (W : Z.Opens) (p q : Z ⟶ X.left) (D : Z ⟶ Y.total.left)
    (Δ : X.left ⟶ Z) (hp : W ≤ p ⁻¹ᵁ U) (hq : W ≤ q ⁻¹ᵁ U)
    (hD : W ≤ D ⁻¹ᵁ C.U) (hΔ : U ≤ Δ ⁻¹ᵁ W)
    (hzero : Δ ≫ D = X.hom ≫ Y.origin.left)
    (hker : RingHom.ker (Δ.appLE W U hΔ).hom ≤
      Ideal.span {p.appLE U W hp t - q.appLE U W hq t}) :
    ∃ r : Fin d → Γ(Z, W), ∀ i, D.appLE C.U W hD (C.coord i) =
      (p.appLE U W hp t - q.appLE U W hq t) * r i := by
  have he : ⊤ ≤ Y.origin.left ⁻¹ᵁ C.U := by
    intro a _
    change Y.origin.left a ∈ C.U
    rw [show a = (⊥ : PrimeSpectrum F) from Subsingleton.elim (α := PrimeSpectrum F) _ _]
    exact C.he
  have hdiv (i : Fin d) : p.appLE U W hp t - q.appLE U W hq t ∣
      D.appLE C.U W hD (C.coord i) := by
    apply Ideal.mem_span_singleton.mp
    apply hker
    change Δ.appLE W U hΔ (D.appLE C.U W hD (C.coord i)) = 0
    rw [appLE_square Δ D X.hom Y.origin.left hzero U W C.U hΔ hD he]
    have hz : Y.origin.left.appLE C.U ⊤ he (C.coord i) = 0 := by
      have hval : (Scheme.ΓSpecIso (.of F)).hom
          (Y.origin.left.appLE C.U ⊤ he (C.coord i)) = 0 := good.1 i
      apply_fun (Scheme.ΓSpecIso (.of F)).inv at hval
      simpa using hval
    rw [hz, map_zero]
  choose r hr using hdiv
  exact ⟨r,hr⟩

end Q484.Curve


