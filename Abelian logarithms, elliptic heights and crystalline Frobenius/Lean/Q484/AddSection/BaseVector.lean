import Q484.AddSection.Origin
import Q484.Geometry.TorsorDifference

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.AddSection
open Q484.Geometry Q484.AddGraph Q484.Local Q484.Projection.ProjectiveChart
attribute [local instance] sectionAlgebra
noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {K I : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total) (R : E.points)

private theorem baseLift (i : I)
    (hm : pointSupport A.variety (E.project _ R).toMul ∈ e ⁻¹ᵁ U K i) :
    ∃ u : fieldSource K ⟶ standardObject A e i,
      u ≫ standardMap A e i = (E.project _ R).toMul :=
  origin_lift _ _ _ ((affine_U K i).preimage e) hm

open scoped Classical in
/-- Coordinates of a rational point relative to the chosen section, extended
by zero on charts missing the point. -/
def baseVector (i : I) : Fin E.degree → K :=
  if hm : pointSupport A.variety (E.project _ R).toMul ∈ e ⁻¹ᵁ U K i then
    let u := (baseLift E e R i hm).choose
    if h : R.toMul ≫ E.projection = (u ≫ s i) ≫ E.projection then
      fun d => (Scheme.ΓSpecIso (.of K)).hom (E.torsorDifference R.toMul (u ≫ s i) h d)
    else 0
  else 0

theorem baseVector_off (i : I)
    (h : pointSupport A.variety (E.project _ R).toMul ∉ e ⁻¹ᵁ U K i) :
    baseVector E e s R i = 0 := by
  unfold baseVector
  rw [dite_eq_right h]

private theorem baseVector_restrict {L : Type} [Field L] [Algebra K L]
    (b : fieldSource K ⟶ E.total) (h : R.toMul ≫ E.projection = b ≫ E.projection) :
    vectorAt E (restrictPoints E.total (fieldPointArrow K L) R)
      (Additive.ofMul (fieldPointArrow K L ≫ b)) =
      fun d => algebraMap K L ((Scheme.ΓSpecIso (.of K)).hom
        (E.torsorDifference R.toMul b h d)) := by
  apply vectorAt_unique
  refine Eq.trans ?_ (E.torsorDifference_spec (fieldPointArrow K L ≫ R.toMul)
    (fieldPointArrow K L ≫ b) (by rw [Category.assoc, Category.assoc, h]))
  rw [E.torsorDifference_natural R.toMul b h (fieldPointArrow K L)]
  apply congrArg (E.kernel (Over.mk (fieldSpecMap K L)))
  funext d
  let a := E.torsorDifference R.toMul b h d
  change (Scheme.ΓSpecIso (.of L)).inv (algebraMap K L ((Scheme.ΓSpecIso (.of K)).hom a)) =
    (fieldSpecMap K L).appTop a
  have ha : (Scheme.ΓSpecIso (.of L)).hom ((fieldSpecMap K L).appTop a) =
      algebraMap K L ((Scheme.ΓSpecIso (.of K)).hom a) :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality
      (CommRingCat.ofHom (algebraMap K L))) a
  rw [← ha]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of L)).hom_inv_id _

theorem baseVector_apply (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    {L : Type} [Field L] [Algebra K L] (i : I)
    (hy : (E.project _ (restrictPoints E.total (fieldPointArrow K L) R)).toMul.left
      (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K i) (d : Fin E.degree) :
    vectorAt E (restrictPoints E.total (fieldPointArrow K L) R)
      (sectionValueAt E e s i (E.project _ (restrictPoints E.total (fieldPointArrow K L) R)) hy)
        d = algebraMap K L (baseVector E e s R i d) := by
  let y := E.project _ (restrictPoints E.total (fieldPointArrow K L) R)
  have ho : fieldPointArrow K L ≫ (E.project _ R).toMul = y.toMul :=
    (Category.assoc (fieldPointArrow K L) R.toMul E.projection).symm
  have hm : pointSupport A.variety (E.project _ R).toMul ∈ e ⁻¹ᵁ U K i := by
    change y.toMul.left (⊥ : PrimeSpectrum L) ∈ _ at hy
    rw [← ho] at hy
    change (E.project _ R).toMul.left ((fieldPointArrow K L).left (⊥ : PrimeSpectrum L)) ∈ _ at hy
    rw [show (fieldPointArrow K L).left (⊥ : PrimeSpectrum L) = (⊥ : PrimeSpectrum K) from
      Subsingleton.elim (α := PrimeSpectrum K) _ _] at hy
    exact hy
  let u := (baseLift E e R i hm).choose
  have hu : u ≫ standardMap A e i = (E.project _ R).toMul :=
    (baseLift E e R i hm).choose_spec
  have h : R.toMul ≫ E.projection = (u ≫ s i) ≫ E.projection := by
    rw [Category.assoc, hs, hu]
    rfl
  have hc : chartPull (ambientEval _ y.toMul hy) = fieldPointArrow K L ≫ u := by
    apply standardMap_cancel A e i
    rw [chartPoint_eq, Category.assoc, hu, ho]
  have he : sectionValueAt E e s i y hy = Additive.ofMul (fieldPointArrow K L ≫ u ≫ s i) := by
    unfold sectionValueAt
    rw [hc, Category.assoc]
  change vectorAt E _ (sectionValueAt E e s i y hy) d = _
  rw [he, baseVector_restrict E R (u ≫ s i) h]
  unfold baseVector
  rw [dite_eq_left hm]
  dsimp only
  rw [dite_eq_left h]

end
end Q484.AddSection
