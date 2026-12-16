import Q484.Geometry.PullChart

open CategoryTheory AlgebraicGeometry Q484.Geometry

namespace Q484.Local

universe u
variable {K : Type u} [Field K] {X Y Z : Scheme.{u}}

theorem pull_section_value (f : X ⟶ Y) (U : Y.Opens) (s : Γ(Y, U))
    (x : Spec (.of K) ⟶ X) (hx : x (⊥ : PrimeSpectrum K) ∈ f ⁻¹ᵁ U) :
    sectionValue (f ⁻¹ᵁ U) (f.app U s) x hx = sectionValue U s (x ≫ f) hx :=
  Q484.Geometry.sectionValue_pull f U s x hx

theorem pull_section_value_comp (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Opens) (s : Γ(Z, U))
    (x : Spec (.of K) ⟶ X) (hx : x (⊥ : PrimeSpectrum K) ∈ f ⁻¹ᵁ (g ⁻¹ᵁ U)) :
    sectionValue (f ⁻¹ᵁ (g ⁻¹ᵁ U)) (f.app (g ⁻¹ᵁ U) (g.app U s)) x hx =
      sectionValue U s ((x ≫ f) ≫ g) hx :=
  (pull_section_value f (g ⁻¹ᵁ U) (g.app U s) x hx).trans
    (pull_section_value g U s (x ≫ f) hx)

end Q484.Local
