import Q484.Geometry.OrbitDense
import Q484.Readout.DenseKernel
import Q484.Readout.Tower
import Q484.Geometry.Milne

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Readout

variable {K L : Type} [Field K] [Field L] [IsAlgClosed L]

set_option backward.isDefEq.respectTransparency false in
theorem curveComplexFiberDescends (X : Over (Spec (.of L)))
    [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    [Finite (fieldSource L ⟶ X)] (g : Spec (.of ℂ) ⟶ X.left) :
    ∃ x : fieldSource L ⟶ X, (g ≫ X.hom) ≫ x.left = g := by
  have closed (x : fieldSource L ⟶ X) : IsClosed (Set.range x.left) := by
    have : IsClosedImmersion (x.left ≫ X.hom) := by rw [Over.w]; change IsClosedImmersion (𝟙 _); infer_instance
    have : IsClosedImmersion x.left := IsClosedImmersion.of_comp x.left X.hom
    exact (Scheme.Hom.isClosedEmbedding x.left).isClosed_range
  have h : g (⊥ : PrimeSpectrum ℂ) ∈ ⋃ x : fieldSource L ⟶ X, Set.range x.left := by
    apply closure_minimal _ (isClosed_iUnion_of_finite closed) (denseRange_pointSupport X _)
    rintro _ ⟨x, rfl⟩
    exact Set.mem_iUnion.mpr ⟨x, (⊥ : PrimeSpectrum L), rfl⟩
  obtain ⟨x, t, ht⟩ := Set.mem_iUnion.mp h
  obtain ⟨p, _, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := x.left) _ _ ht.symm
  have : IsDominant (pullback.fst g x.left) := by
    constructor
    intro z
    exact subset_closure ⟨p, @Subsingleton.elim (PrimeSpectrum ℂ) _ _ _⟩
  have hx : x.left ≫ X.hom = 𝟙 (Spec (.of L)) := Over.w x
  refine ⟨x, Eq.symm ?_⟩
  apply ext_of_isDominant_of_isSeparated X.hom (by rw [Category.assoc, hx]; exact (Category.comp_id (g ≫ X.hom)).symm)
    (pullback.fst g x.left)
  have eq := pullback.condition (f := g) (g := x.left)
  have hh := congrArg (fun a => a ≫ X.hom) eq
  rw [Category.assoc, Category.assoc, hx] at hh
  have hh2 : pullback.fst g x.left ≫ g ≫ X.hom = pullback.snd g x.left :=
    hh.trans (Category.comp_id _)
  rw [← Category.assoc, hh2]
  exact eq

variable [Algebra K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
theorem curveComplexFiniteDivision (A : AbelianVariety K) {m : ℕ}
    (a : A.pointsOver ℂ) (p : A.pointsOver L)
    (ha : m • a = towerPoints K L ℂ A.variety p)
    (hf : Finite {x : A.pointsOver L // m • x = p}) :
    ∃ q : A.pointsOver L, towerPoints K L ℂ A.variety q = a := by
  let f := (A.multiplication m).left
  have hw : f ≫ A.variety.hom = A.variety.hom := Over.w (A.multiplication m)
  have : IsProper (f ≫ A.variety.hom) := by rw [hw]; infer_instance
  have : IsProper f := IsProper.of_comp f A.variety.hom
  let X := Over.mk (pullback.snd f p.toMul.left)
  have : IsProper X.hom := by change IsProper (pullback.snd f p.toMul.left); infer_instance
  have hx (x : fieldSource L ⟶ X) : (x.left ≫ pullback.fst f p.toMul.left) ≫ f = p.toMul.left := by
    have h : x.left ≫ pullback.snd f p.toMul.left = 𝟙 _ := Over.w x
    rw [Category.assoc, pullback.condition, ← Category.assoc, h, Category.id_comp]
  let toPoint (x : fieldSource L ⟶ X) : A.pointsOver L :=
    Additive.ofMul (Over.homMk (x.left ≫ pullback.fst f p.toMul.left) (by
      rw [← hw, ← Category.assoc, hx]; exact Over.w p.toMul))
  have hpt (x : fieldSource L ⟶ X) : m • toPoint x = p := by
    have h : (toPoint x).toMul ≫ A.multiplication m = p.toMul := Over.OverMorphism.ext (hx x)
    rw [A.multiplication_apply, natCast_zsmul] at h
    exact Additive.toMul.injective h
  have : Finite (fieldSource L ⟶ X) := by
    apply Finite.of_injective (fun x => (⟨toPoint x, hpt x⟩ : {q : A.pointsOver L // m • q = p}))
    intro x y h
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact congrArg (fun z : A.pointsOver L => z.toMul.left) (congrArg Subtype.val h)
    · exact (Over.w x).trans (Over.w y).symm
  have h : a.toMul ≫ A.multiplication m = towerArrow K L ℂ ≫ p.toMul := by
    rw [A.multiplication_apply, natCast_zsmul]
    exact congrArg Additive.toMul ha
  have he : a.toMul.left ≫ f = fieldSpecMap L ℂ ≫ p.toMul.left :=
    congrArg (fun z : Over.mk (fieldSpecMap K ℂ) ⟶ A.variety => z.left) h
  obtain ⟨x, heq⟩ := curveComplexFiberDescends X (pullback.lift a.toMul.left (fieldSpecMap L ℂ) he)
  change (_ ≫ pullback.snd f p.toMul.left) ≫ x.left = _ at heq
  rw [pullback.lift_snd] at heq
  refine ⟨toPoint x, ?_⟩
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  change fieldSpecMap L ℂ ≫ x.left ≫ pullback.fst f p.toMul.left = a.toMul.left
  rw [← Category.assoc, heq, pullback.lift_fst]

end Q484.JointCrystal



