import Q484.Curve.DiagonalDenominator
import Q484.Geometry.BasicDenominator
import Q484.Geometry.SpecBasic
import Q484.Geometry.Adapted
import Q484.Local.ChartFraction

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {R A : Type} [CommRing R] [CommRing A] [IsDomain A]

theorem principal_section_fraction (s : R)
    (x : Γ(Spec (.of R), PrimeSpectrum.basicOpen s)) :
    ∃ n : ℕ, ∃ a : R, affineConst (PrimeSpectrum.basicOpen s) a =
      affineConst (PrimeSpectrum.basicOpen s) s ^ n * x := by
  suffices h : ∀ (U : (Spec (.of R)).Opens),
      U = (Spec (.of R)).basicOpen ((Scheme.ΓSpecIso (.of R)).inv s) →
      ∀ y : Γ(Spec (.of R), U), ∃ n : ℕ, ∃ a : R, affineConst U a = affineConst U s ^ n * y from
    h _ (specBasic (.of R) s).symm x
  rintro _ rfl y
  obtain ⟨n,a,ha⟩ := basicDenominator (isAffineOpen_top (Spec (.of R)))
    ((Scheme.ΓSpecIso (.of R)).inv s) y
  refine ⟨n,(Scheme.ΓSpecIso (.of R)).hom a,?_⟩
  unfold affineConst
  simp only [ConcreteCategory.comp_apply]
  rw [show (Scheme.ΓSpecIso (.of R)).inv ((Scheme.ΓSpecIso (.of R)).hom a) = a from
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of R)).hom_inv_id a]
  exact ha

theorem principal_section_unit (s : R) : IsUnit (affineConst (PrimeSpectrum.basicOpen s) s) := by
  suffices h : ∀ (U : (Spec (.of R)).Opens),
      U = (Spec (.of R)).basicOpen ((Scheme.ΓSpecIso (.of R)).inv s) →
      IsUnit (affineConst U s) from h _ (specBasic (.of R) s).symm
  rintro _ rfl
  let a := (Scheme.ΓSpecIso (.of R)).inv s
  have := (isAffineOpen_top (Spec (.of R))).isLocalization_basicOpen a
  exact IsLocalization.map_units Γ(Spec (.of R), (Spec (.of R)).basicOpen a)
    (⟨a,Submonoid.mem_powers _⟩ : Submonoid.powers a)

theorem affineConst_eval {L : Type} [Field L] (φ : R →+* L)
    (U : (Spec (.of R)).Opens) (hx : Spec.map (CommRingCat.ofHom φ) (⊥ : PrimeSpectrum L) ∈ U)
    (a : R) : sectionValue U (affineConst U a) (Spec.map (CommRingCat.ofHom φ)) hx = φ a := by
  let x := Spec.map (CommRingCat.ofHom φ)
  have he := sectionValue_pullLE (𝟙 (Spec (.of R))) ⊤ U (by simp)
    ((Scheme.ΓSpecIso (.of R)).inv a) x hx
  refine he.trans ?_
  simp only [Category.comp_id]
  unfold sectionValue
  rw [show x.appLE ⊤ ⊤ _ = x.appTop from Scheme.Hom.appLE_eq_app x (U := ⊤)]
  have h : x.appTop ((Scheme.ΓSpecIso (.of R)).inv a) = (Scheme.ΓSpecIso (.of L)).inv (φ a) :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)).symm a
  rw [h]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of L)).inv_hom_id (φ a)

end Q484.Curve
