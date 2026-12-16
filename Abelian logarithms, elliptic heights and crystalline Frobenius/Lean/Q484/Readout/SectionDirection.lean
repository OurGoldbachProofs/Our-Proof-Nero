import Q484.Readout.StandardTangent
import Q484.Readout.DualTranslation
import Q484.Readout.SectionDerivation

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry Q484.Local Q484.Spread Q484.TangentBase

set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

theorem sectionDirectionDerivations {K : Type} [Field K]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n : ℕ}
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ) (hU : IsAffineOpen C.U)
    (c : E.parameters (Fin n)) (good : chartGood c) :
    letI := (sectionConstants C).toAlgebra
    ∃ D : Fin n → Derivation K Γ(E.total.left, C.U) Γ(E.total.left, C.U),
    ∀ [Algebra K ℂ] (y : fieldRows E.total ℂ) (hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U)
      (s : Γ(E.total.left,C.U)) (i : Fin n),
      Lie.eval _ _ ((baseCoordinates ℂ c good).symm (Pi.single i 1))
        ((translatedSectionChart C y hy s).germ ()) =
      sectionValue C.U (D i s) y.toMul.left hy := by
  letI := (sectionConstants C).toAlgebra
  choose v hv using standardTangent_projection c good
  choose D hD using fun i => invariantBaseDerivation C hU rfl (v i)
  refine ⟨D, ?_⟩
  intro _ y hy s i
  let w := (baseCoordinates ℂ c good).symm (Pi.single i 1)
  let f := (pointTranslation (ambientAddEquiv E.total ℂ y)).left ≫ baseProj E.total ℂ
  obtain ⟨φ, hφ, hs⟩ := hD i ℂ y.toMul hy
  have he : Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec = tangentPoint w ≫ f :=
    hφ.trans (tangentPoint_translation (E := E) y (v i) w (hv i ℂ)).symm
  have hm : f (pointSupport _ (baseOrigin ℂ E.origin)) ∈ C.U :=
    (translatedSectionChart C y hy s).he
  exact (invariantBase_germ w C.U hU f hm φ he s).trans (hs s)

theorem sectionDirections {K : Type} [Field K]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n : ℕ}
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ) (hU : IsAffineOpen C.U)
    (c : E.parameters (Fin n)) (good : chartGood c) :
    ∃ D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U),
    ∀ [Algebra K ℂ] (y : fieldRows E.total ℂ) (hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U)
      (s : Γ(E.total.left,C.U)) (i : Fin n),
      Lie.eval _ _ ((baseCoordinates ℂ c good).symm (Pi.single i 1))
        ((translatedSectionChart C y hy s).germ ()) =
      sectionValue C.U (D i s) y.toMul.left hy := by
  letI := (sectionConstants C).toAlgebra
  obtain ⟨D, hD⟩ := sectionDirectionDerivations (E := E) C hU c good
  exact ⟨fun i s => D i s, hD⟩

end Q484.Readout


