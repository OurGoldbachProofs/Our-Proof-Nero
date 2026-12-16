import Q484.Geometry.TorsorLocal
import Q484.Geometry.SectionScalar

open CategoryTheory AlgebraicGeometry
namespace Q484.Geometry
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {T : Over (Spec (.of K))} (h : Γ(T.left, ⊤))

abbrev poleOpen : Over (Spec (.of K)) :=
  Over.mk ((T.left.basicOpen h).ι ≫ T.hom)

abbrev poleInclusion : poleOpen (T := T) h ⟶ T :=
  Over.homMk (T.left.basicOpen h).ι rfl

theorem existsUnique_polePoint (y : Over.mk (fieldSpecMap K L) ⟶ T)
    (hy : sectionScalar T L h y ≠ 0) :
    ∃! x : Over.mk (fieldSpecMap K L) ⟶ poleOpen (T := T) h,
      x ≫ poleInclusion (T := T) h = y := by
  have hu : IsUnit (y.left.appTop h) := by
    have hh := (isUnit_iff_ne_zero.mpr hy).map (Scheme.ΓSpecIso (.of L)).inv.hom
    have he := ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of L)).hom_inv_id
      (y.left.appTop h)
    simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at he
    exact he ▸ hh
  have hm : y.left (⊥ : PrimeSpectrum L) ∈ T.left.basicOpen h := by
    change (⊥ : PrimeSpectrum L) ∈ y.left ⁻¹ᵁ T.left.basicOpen h
    rw [Scheme.preimage_basicOpen]
    exact (Scheme.basicOpen_of_isUnit _ hu).ge (show (⊥ : PrimeSpectrum L) ∈
      (⊤ : (Over.mk (fieldSpecMap K L)).left.Opens) from trivial)
  refine ⟨liftOpenPoint (T.left.basicOpen h) y hm,
    liftOpenPoint_fac (T.left.basicOpen h) y hm, ?_⟩
  intro z hz
  apply Over.OverMorphism.ext
  apply (cancel_mono (T.left.basicOpen h).ι).mp
  exact congrArg (fun w : Over.mk (fieldSpecMap K L) ⟶ T => w.left)
    (hz.trans (liftOpenPoint_fac (T.left.basicOpen h) y hm).symm)

end
end Q484.Geometry
