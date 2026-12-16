import Q484.Local.RelativeIncidence
import Q484.AddChange.BaseChange

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.AddChange
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local

variable {K F L : Type} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
    {A E : Over (Spec (.of K))} (σ : F →ₐ[K] L)

theorem otherShiftBase {T : Type} [Finite T] (t : T → (Over.mk (fieldSpecMap K F) ⟶ A)) :
    (Pi.lift (fun i => changeArrow σ ≫ t i)).left (⊥ : PrimeSpectrum L) =
      (Pi.lift t).left (⊥ : PrimeSpectrum F) := by
  have he : Pi.lift (fun i => changeArrow σ ≫ t i) = changeArrow σ ≫ Pi.lift t := by
    apply Pi.hom_ext
    intro i
    rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π]
  rw [he]
  change (Pi.lift t).left ((changeArrow σ).left (⊥ : PrimeSpectrum L)) = _
  rw [Subsingleton.elim (α := PrimeSpectrum F)
    ((changeArrow σ).left (⊥ : PrimeSpectrum L)) (⊥ : PrimeSpectrum F)]

variable [GrpObj A] [IsCommMonObj A] {Lab Fac Tor : Type} [Fintype Tor] [DecidableEq Tor]
    (j : E ⟶ A) (label : Fac → Tor → (Over.mk (fieldSpecMap K F) ⟶ A)) (g : ℕ)

theorem relativeSchemeIncidence_change (a : Fac) :
    relativeSchemeIncidence (fieldSpecMap K L) j
      (fun b u => changeArrow σ ≫ label b u) g a =
    relativeSchemeIncidence (fieldSpecMap K F) j label g a := by
  ext t
  simp only [relativeSchemeIncidence, Finset.mem_filter, otherShiftBase σ (fun i => label a (t i))]

theorem relativeSchemeLoci_change (S : Finset Lab) (a : Fac) :
    relativeSchemeLoci (fieldSpecMap K L) j (fun b u => changeArrow σ ≫ label b u) g S a =
    relativeSchemeLoci (fieldSpecMap K F) j label g S a := by
  unfold relativeSchemeLoci
  simp only [relativeSchemeIncidence_change σ j label g a]

end Q484.Local

