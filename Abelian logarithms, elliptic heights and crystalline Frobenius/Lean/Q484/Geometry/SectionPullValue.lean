import Q484.Geometry.PullChart
import Q484.PositiveSection.Bounded

open CategoryTheory AlgebraicGeometry MvPolynomial Q484.PositiveSection

namespace Q484.Geometry

/-- Evaluation of a pulled-back section at a complex point. -/
theorem sectionPullValue {Y Z : Scheme.{0}} (x : Spec (.of ℂ) ⟶ Y) (e : Y ⟶ Z)
    (U : Z.Opens) (a : Γ(Z, U)) (hx : x (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U) :
    sectionValue (e ⁻¹ᵁ U) (e.app U a) x hx = sectionValue U a (x ≫ e) hx :=
  sectionValue_pull e U a x hx

theorem sectionScalar_chartEquation {K σ B L : Type} [Field K] [NontriviallyNormedField L]
    [Algebra K L] [CommRing B] [Algebra K B]
    (q : MvPolynomial σ K →ₐ[K] B) (j : Option σ) (φ : B →ₐ[K] L) :
    sectionScalar (specFamilySource K B) L (chartEquation q j) (specFamily φ) =
      φ (Option.elim j 1 (fun k => q (X k))) := by
  let b := Option.elim j (1 : B) (fun k => q (X k))
  have he : (specFamily φ).left.appTop ((Scheme.ΓSpecIso (.of B)).inv b) =
      (Scheme.ΓSpecIso (.of L)).inv (φ b) :=
    ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.toRingHom)).symm b
  change (Scheme.ΓSpecIso (.of L)).hom ((specFamily φ).left.appTop
    ((Scheme.ΓSpecIso (.of B)).inv b)) = φ b
  rw [he]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of L)).inv_hom_id (φ b)

end Q484.Geometry
