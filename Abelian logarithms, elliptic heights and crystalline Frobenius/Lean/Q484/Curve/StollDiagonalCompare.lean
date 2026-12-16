import Q484.Curve.StollDualPair
import Q484.Curve.StollDualGenericCoeff
import Q484.Curve.MapThreshold

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local Q484.Spread Module
open scoped CategoryTheory.MonObj
attribute [local instance] Lie.localAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
variable {k : Type} [Field k] (X : Over (Spec (.of k))) [IsIntegral X.left]
    [Algebra k X.left.functionField]
local notation "F" => X.left.functionField
local notation "eta" => X.left.fromSpecStalk (genericPoint X.left)

private theorem stollGenericBase (x : fieldSource k ⟶ X)
    [IsScalarTower k (stollStalk X x) F] (D : Derivation k F F) :
    (Spec.map (CommRingCat.ofHom (stollDualLift D)) ≫ eta) ≫ X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber F))) := by
  have cx : closure ({genericPoint X.left} : Set X.left) = Set.univ :=
    (IrreducibleSpace.isIrreducible_univ X.left).closure_genericPoint isClosed_univ
  have gx : genericPoint X.left ⤳ pointSupport X x :=
    specializes_iff_mem_closure.mpr (by rw [cx]; trivial)
  have he : Spec.map (CommRingCat.ofHom (algebraMap (stollStalk X x) F)) ≫
      X.left.fromSpecStalk (pointSupport X x) = eta :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk (X := X.left)
      (x := genericPoint X.left) (y := pointSupport X x) gx
  rw [← he,Category.assoc,Category.assoc,stalk_to_base,← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change stollDualLift D (algebraMap (stollStalk X x) F (algebraMap k (stollStalk X x) a)) = _
  rw [← IsScalarTower.algebraMap_apply k (stollStalk X x) F]
  exact stollDualLift_algebraMap D a

variable (A : AbelianVariety k) {n : ℕ} (chart : A.parameters (Fin n)) (f : X ⟶ A.variety)

private theorem stollGenericDiagonalValue (U : X.left.Opens) [hne : Nonempty U]
    (t : Γ(X.left,U)) (P : Module.Dual k (Fin n → k) →ₗ[k] Module.Dual F (Derivation k F F))
    (hP : letI : Algebra Γ(X.left,U) F := (X.left.germToFunctionField U).hom.toAlgebra
          IsMapDifferential X U t A chart f P)
    (D : Derivation k F F) (T : Over (Spec (.of k))) (u v : T ⟶ X)
    (hT : T.left = Spec (.of (DualNumber F)))
    (e₁ : (eqToHom hT.symm) ≫ u.left = Spec.map (CommRingCat.ofHom (stollDualLift D)) ≫ eta)
    (e₂ : (eqToHom hT.symm) ≫ v.left = Spec.map (CommRingCat.ofHom (stollDualLift (0 : Derivation k F F))) ≫ eta)
    (ℓ : Module.Dual k (Fin n → k)) :
    let m := (eqToHom hT.symm) ≫ ((u ≫ f) * (v ≫ f)⁻¹).left
    ∃ h : ⊤ ≤ m ⁻¹ᵁ chart.U, P ℓ D = ∑ i, ℓ (Pi.single i 1) •
      (stollDualEval chart.U m h (chart.coord i)).snd := by
  obtain ⟨Z,p,q,diff,Δ,sq,dp,dq,glob,W,hp,hq,hd,hΔ,r,hr,rfl⟩ := hP
  let b := sq.lift u.left v.left ((Over.w _).trans (Over.w _).symm)
  have bp : b ≫ p = u.left := sq.lift_fst _ _ _
  have bq : b ≫ q = v.left := sq.lift_snd _ _ _
  let w := eqToHom hT.symm ≫ b
  have wp : w ≫ p = Spec.map (CommRingCat.ofHom (stollDualLift D)) ≫ eta := by
    unfold w; rw [Category.assoc,bp,e₁]
  have wq : w ≫ q = Spec.map (CommRingCat.ofHom (stollDualLift (0 : Derivation k F F))) ≫ eta := by
    unfold w; rw [Category.assoc,bq,e₂]
  have hf : w ≫ diff = eqToHom hT.symm ≫ ((u ≫ f) * (v ≫ f)⁻¹).left := by
    unfold w; rw [Category.assoc,glob T u v b bp bq]
  have hzero := stollDualGenericPair X D Z p q Δ sq dp dq w wp wq
  have hw := stollDualGenericOpen X Z Δ w hzero U ⟨_,(Classical.choice hne).property⟩ W hΔ
  have h : ⊤ ≤ (w ≫ diff) ⁻¹ᵁ chart.U := fun y hy => hd (hw hy)
  dsimp only
  rw [← hf]
  refine ⟨h,?_⟩
  change D (X.left.germToFunctionField U t) *
    ∑ i, ℓ (Pi.single i 1) • X.left.germToFunctionField U (Δ.appLE W U hΔ (r i)) = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [stollDualGenericCoeff X D Z p q Δ sq dp dq w wp wq diff U chart.U W hp hq hd hΔ t (r i)
    (chart.coord i) (hr i) h,mul_smul_comm]

theorem stollDiagonalCompare (x : fieldSource k ⟶ X) [IsScalarTower k (stollStalk X x) F]
    (A : AbelianVariety k) {n : ℕ} (chart : A.parameters (Fin n)) (f : X ⟶ A.variety)
    (U : X.left.Opens) [Nonempty U] (t : Γ(X.left,U))
    (V : X.left.Opens) [Nonempty V] (s : Γ(X.left,V))
    (P Q : Module.Dual k (Fin n → k) →ₗ[k] Module.Dual F (Derivation k F F))
    (hP : letI : Algebra Γ(X.left,U) F := (X.left.germToFunctionField U).hom.toAlgebra
          IsMapDifferential X U t A chart f P)
    (hQ : letI : Algebra Γ(X.left,V) F := (X.left.germToFunctionField V).hom.toAlgebra
          IsMapDifferential X V s A chart f Q) : P = Q := by
  apply LinearMap.ext
  intro ℓ
  apply LinearMap.ext
  intro D
  let T := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber F))))
  let u : T ⟶ X := Over.homMk _ (stollGenericBase X x D)
  let v : T ⟶ X := Over.homMk _ (stollGenericBase X x 0)
  obtain ⟨h,e⟩ := stollGenericDiagonalValue X A chart f U t P hP D T u v rfl
    (Category.id_comp _) (Category.id_comp _) ℓ
  obtain ⟨h',e'⟩ := stollGenericDiagonalValue X A chart f V s Q hQ D T u v rfl
    (Category.id_comp _) (Category.id_comp _) ℓ
  exact e.trans e'.symm

end Q484.Curve
