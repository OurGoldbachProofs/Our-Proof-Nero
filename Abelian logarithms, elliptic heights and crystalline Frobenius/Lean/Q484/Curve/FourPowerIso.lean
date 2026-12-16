import Q484.Curve.KernelVariety
import Q484.Geometry.BasePoints

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
noncomputable section

private abbrev Ω := AlgebraicClosure ℚ

section
variable {S : Scheme} {X Y Z : Over S}
  (π : Fin 4 → (X ⟶ Z)) (ρ : Fin 4 → (Y ⟶ Z))
  (hπ : IsLimit (Fan.mk (f := fun _ : Fin 4 => Z) X π))
  (hρ : IsLimit (Fan.mk (f := fun _ : Fin 4 => Z) Y ρ))

/-- The unique comparison in the slice over the base scheme. -/
def fourPowerOverIso : X ≅ Y :=
  hπ.conePointUniqueUpToIso hρ

theorem fourPowerOverIso_proj (i : Fin 4) :
    (fourPowerOverIso π ρ hπ hρ).hom ≫ ρ i = π i :=
  hρ.fac (Fan.mk (f := fun _ : Fin 4 => Z) X π) (Discrete.mk i)

end

variable (W E : AbelianVariety ℚ) (f : W.variety ⟶ E.variety) [IsMonHom f]
  (P : AbelianVariety Ω)
  (π : Fin 4 → (ambientBase (schemeKernel f) Ω ⟶ ambientBase E.variety Ω))
  (ρ : Fin 4 → (P.variety ⟶ ambientBase E.variety Ω))
  (hπ : IsLimit (Fan.mk (f := fun _ : Fin 4 => ambientBase E.variety Ω)
    (ambientBase (schemeKernel f) Ω) π))
  (hρ : IsLimit (Fan.mk (f := fun _ : Fin 4 => ambientBase E.variety Ω) P.variety ρ))

def fourPowerIso :
    pullback (schemeKernel f).hom (fieldSpecMap ℚ Ω) ≅ P.variety.left :=
  (Over.forget _).mapIso (fourPowerOverIso π ρ hπ hρ)

theorem fourPowerIso_over :
    (fourPowerIso W E f P π ρ hπ hρ).hom ≫ P.variety.hom =
      pullback.snd (schemeKernel f).hom (fieldSpecMap ℚ Ω) :=
  Over.w (fourPowerOverIso π ρ hπ hρ).hom

abbrev fourPowerKernelVariety : AbelianVariety ℚ :=
  kernelVariety W E f P (fourPowerIso W E f P π ρ hπ hρ)
    (fourPowerIso_over W E f P π ρ hπ hρ)

theorem fourPowerKernelVariety_eq :
    (fourPowerKernelVariety W E f P π ρ hπ hρ).variety = schemeKernel f := rfl

end
end Q484.Curve
