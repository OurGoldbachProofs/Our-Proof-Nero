import Q484.Curve.DiagonalContinuity
import Q484.Geometry.AmbientAdd

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local
open scoped TensorProduct CategoryTheory.MonObj
noncomputable section
attribute [local instance] sectionAlgebra

variable {F L : Type} [Field F] [NontriviallyNormedField L] [Algebra F L]
    (X : Over (Spec (.of F))) (U : X.left.Opens) (hU : IsAffineOpen U)
    (x : L → (Over.mk (fieldSpecMap F L) ⟶ X))
    (hx : ∀ z, (x z).left (⊥ : PrimeSpectrum L) ∈ U)
    (A : AbelianVariety F) (f : X ⟶ A.variety)

set_option maxHeartbeats 2500000 in
include hU hx in
theorem curvePairGlobal :
    ∃ (Z : Scheme.{0}) (π₁ π₂ : Z ⟶ X.left) (diff : Z ⟶ A.variety.left)
      (Δ : X.left ⟶ Z) (pairMap : Spec (.of (Γ(X.left, U) ⊗[F] Γ(X.left, U))) ⟶ Z),
      let pair := diagonalPair (fun z => ambientEval U (x z) (hx z)) pairMap
      IsPullback π₁ π₂ X.hom X.hom ∧
      (∀ w z, pair w z ≫ π₁ = (x w).left) ∧
      (∀ w z, pair w z ≫ π₂ = (x z).left) ∧
      (∀ w z, pair w z ≫ diff = (((x w ≫ f) * (x z ≫ f)⁻¹)).left) ∧
      (∀ z, pair z z = (x z).left ≫ Δ) ∧
      Δ ≫ π₁ = 𝟙 _ ∧ Δ ≫ π₂ = 𝟙 _ ∧ Δ ≫ diff = X.hom ≫ A.origin.left ∧
      (∀ (T : Over (Spec (.of F))) (u v : T ⟶ X) (q : T.left ⟶ Z),
        q ≫ π₁ = u.left → q ≫ π₂ = v.left →
        q ≫ diff = ((u ≫ f) * (v ≫ f)⁻¹).left) := by
  let P := pullback X.hom X.hom
  let π₁ : P ⟶ X.left := pullback.fst _ _
  let π₂ : P ⟶ X.left := pullback.snd _ _
  let Z := Over.mk (π₁ ≫ X.hom)
  let a : Z ⟶ X := Over.homMk π₁ rfl
  let b : Z ⟶ X := Over.homMk π₂ pullback.condition.symm
  let diff := (a ≫ f) * (b ≫ f)⁻¹
  let Δ := pullback.lift (𝟙 X.left) (𝟙 X.left) (rfl : 𝟙 X.left ≫ X.hom = 𝟙 X.left ≫ X.hom)
  let R := Γ(X.left,U) ⊗[F] Γ(X.left,U)
  let i : Γ(X.left,U) →ₐ[F] R := Algebra.TensorProduct.includeLeft
  let j : Γ(X.left,U) →ₐ[F] R := Algebra.TensorProduct.includeRight
  let k : Over.mk (chartBase F Γ(X.left,U)) ⟶ X :=
    Over.homMk hU.fromSpec (sectionAlgebra_fromSpec (A := X) U hU)
  let u := chartPull i ≫ k
  let v := chartPull j ≫ k
  let m : Spec (.of R) ⟶ P := pullback.lift u.left v.left ((Over.w u).trans (Over.w v).symm)
  let pair := diagonalPair (fun z => ambientEval U (x z) (hx z)) m
  let ev := fun w z => Algebra.TensorProduct.lift (ambientEval U (x w) (hx w))
    (ambientEval U (x z) (hx z)) (fun _ _ => Commute.all _ _)
  have h₁ (w z) : pair w z ≫ π₁ = (x w).left := by
    unfold pair diagonalPair π₁ m
    rw [Category.assoc,pullback.lift_fst]
    change Spec.map (CommRingCat.ofHom (ev w z).toRingHom) ≫
      Spec.map (CommRingCat.ofHom i.toRingHom) ≫ hU.fromSpec = _
    have hi : CommRingCat.ofHom i.toRingHom ≫ CommRingCat.ofHom (ev w z).toRingHom =
        CommRingCat.ofHom (ambientEval U (x w) (hx w)).toRingHom := by
      ext y
      change ev w z (i y) = ambientEval U (x w) (hx w) y
      change ev w z (y ⊗ₜ[F] (1 : Γ(X.left,U))) = _
      simp [ev,Algebra.TensorProduct.lift_tmul]
    rw [← Spec.map_comp_assoc,hi,ambientEval_fromSpec U (x w) (hx w) hU]
  have h₂ (w z) : pair w z ≫ π₂ = (x z).left := by
    unfold pair diagonalPair π₂ m
    rw [Category.assoc,pullback.lift_snd]
    change Spec.map (CommRingCat.ofHom (ev w z).toRingHom) ≫
      Spec.map (CommRingCat.ofHom j.toRingHom) ≫ hU.fromSpec = _
    have hj : CommRingCat.ofHom j.toRingHom ≫ CommRingCat.ofHom (ev w z).toRingHom =
        CommRingCat.ofHom (ambientEval U (x z) (hx z)).toRingHom := by
      ext y
      change ev w z (j y) = ambientEval U (x z) (hx z) y
      change ev w z ((1 : Γ(X.left,U)) ⊗ₜ[F] y) = _
      simp [ev,Algebra.TensorProduct.lift_tmul]
    rw [← Spec.map_comp_assoc,hj,ambientEval_fromSpec U (x z) (hx z) hU]
  have d₁ : Δ ≫ π₁ = 𝟙 _ := pullback.lift_fst _ _ _
  have d₂ : Δ ≫ π₂ = 𝟙 _ := pullback.lift_snd _ _ _
  refine ⟨P,π₁,π₂,diff.left,Δ,m,IsPullback.of_hasPullback _ _,h₁,h₂,?_,?_,d₁,d₂,?_,?_⟩
  · intro w z
    let q : Over.mk (fieldSpecMap F L) ⟶ Z := Over.homMk (pair w z)
      (by change pair w z ≫ π₁ ≫ X.hom = _; rw [← Category.assoc,h₁]; exact Over.w (x w))
    have ha : q ≫ a = x w := Over.OverMorphism.ext (h₁ w z)
    have hb : q ≫ b = x z := Over.OverMorphism.ext (h₂ w z)
    have ht : q ≫ diff = (x w ≫ f) * (x z ≫ f)⁻¹ := by
      unfold diff
      rw [MonObj.comp_mul,GrpObj.comp_inv,← Category.assoc,← Category.assoc,ha,hb]
    exact congrArg (fun t : Over.mk (fieldSpecMap F L) ⟶ A.variety => t.left) ht
  · intro z
    apply pullback.hom_ext
    · rw [Category.assoc,d₁,Category.comp_id,h₁]
    · rw [Category.assoc,d₂,Category.comp_id,h₂]

  · let q : X ⟶ Z := Over.homMk Δ
      (by change Δ ≫ π₁ ≫ X.hom = _; rw [← Category.assoc,d₁,Category.id_comp])
    let t : X ⟶ fieldSource F := Over.homMk X.hom (Category.comp_id _)
    have ha : q ≫ a = 𝟙 X := Over.OverMorphism.ext d₁
    have hb : q ≫ b = 𝟙 X := Over.OverMorphism.ext d₂
    have hh : q ≫ diff = t ≫ A.origin := by
      change q ≫ ((a ≫ f) * (b ≫ f)⁻¹) = t ≫ (1 : fieldSource F ⟶ A.variety)
      rw [MonObj.comp_mul,GrpObj.comp_inv,← Category.assoc,← Category.assoc,ha,hb,
        mul_inv_cancel,MonObj.comp_one]
    exact congrArg (fun u : X ⟶ A.variety => u.left) hh

  · intro T u v q hq₁ hq₂
    let l : T ⟶ Z := Over.homMk q
      (by change q ≫ π₁ ≫ X.hom = _; rw [← Category.assoc,hq₁]; exact Over.w u)
    have ha : l ≫ a = u := Over.OverMorphism.ext hq₁
    have hb : l ≫ b = v := Over.OverMorphism.ext hq₂
    have ht : l ≫ diff = (u ≫ f) * (v ≫ f)⁻¹ := by
      unfold diff
      rw [MonObj.comp_mul,GrpObj.comp_inv,← Category.assoc,← Category.assoc,ha,hb]
    exact congrArg (fun t : T ⟶ A.variety => t.left) ht

end
end Q484.Curve
