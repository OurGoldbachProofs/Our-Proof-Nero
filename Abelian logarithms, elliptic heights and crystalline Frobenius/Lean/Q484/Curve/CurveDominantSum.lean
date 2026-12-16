import Q484.Curve.CurveDualAssemble
import Q484.Curve.DominantDualSurj

namespace Q484.Curve
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q484.Geometry Q484.Local Q484.TangentBase
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra

variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F] {g : ℕ} {A : AbelianVariety F}
    {Y : Over (Spec (.of F))} [IsIntegral Y.left] [IsIntegral A.variety.left]

set_option maxHeartbeats 3000000 in
theorem curve_dominant_sum
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CompleteSpace L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [Algebra F L]
    (X : Over (Spec (.of F))) (U : X.left.Opens) (morph : X ⟶ A.variety)
    (C : A.parameters (Fin g)) (good : A.goodParameters C) (hC : IsAffineOpen C.U)
    (π : Fin g → (Y ⟶ X)) (f : Y ⟶ A.variety) [IsDominant f.left]
    (hf : Additive.ofMul f = ∑ i, (Additive.ofMul (π i ≫ morph) : schemePoints A.variety Y))
    (V : Y.left.Opens) (hV : IsAffineOpen V) [Nonempty V] [IsDomain Γ(Y.left,V)]
    [Algebra.FiniteType F Γ(Y.left,V)] (h : V ≤ f.left ⁻¹ᵁ C.U) (hπ : ∀ i, V ≤ (π i).left ⁻¹ᵁ U)
    (Z : Scheme.{0}) (π₁ π₂ : Z ⟶ X.left) (diff : Z ⟶ A.variety.left) (Δ : X.left ⟶ Z)
    (hp : IsPullback π₁ π₂ X.hom X.hom) (d₁ : Δ ≫ π₁ = 𝟙 _) (d₂ : Δ ≫ π₂ = 𝟙 _)
    (hglobal : ∀ (T : Over (Spec (.of F))) (u v : T ⟶ X) (q : T.left ⟶ Z),
        q ≫ π₁ = u.left → q ≫ π₂ = v.left →
        q ≫ diff = ((u ≫ morph) * (v ≫ morph)⁻¹).left)
    (W : Z.Opens) (hD : W ≤ diff ⁻¹ᵁ C.U) (hΔ : U ≤ Δ ⁻¹ᵁ W) :
    ∃ ev : Fin g → Γ(X.left,U) →ₐ[F] F,
      ∀ w : Fin g → F, ∃ v : Fin g → Γ(Z,W) →+* DualNumber F,
        (∀ i a, (v i a).fst = ev i (Δ.appLE W U hΔ a)) ∧
        (∀ j, ∑ i, (v i (diff.appLE C.U W hD (C.coord j))).snd = w j) := by
  obtain ⟨x,hx,full⟩ := dominant_dual_surjective p L C good f V hV h
  apply curve_dual_assemble X U Z W Δ hΔ C good hC diff hD (fun i => x ≫ π i) (fun i => hπ i hx)
  intro q
  obtain ⟨y,hy,he⟩ := full q
  let ρ : dualFieldSource F ⟶ fieldSource F := Over.homMk (dualProjection F) (Category.comp_id _)
  let z := ρ ≫ x
  have hz : dualFieldZero F ≫ z = x := by
    unfold z
    rw [← Category.assoc,show dualFieldZero F ≫ ρ = 𝟙 _ from
      Over.OverMorphism.ext (dualSection_proj F),Category.id_comp]
  let u i := y ≫ π i
  let v i := z ≫ π i
  let b := fun i => hp.lift (u i).left (v i).left ((Over.w _).trans (Over.w _).symm)
  let d : Fin g → schemePoints A.variety (dualFieldSource F) :=
    fun i => Additive.ofMul (u i ≫ morph) - Additive.ofMul (v i ≫ morph)
  have hu i : dualFieldZero F ≫ u i = x ≫ π i := by unfold u; rw [← Category.assoc,hy]
  have hv i : dualFieldZero F ≫ v i = x ≫ π i := by unfold v; rw [← Category.assoc,hz]
  refine ⟨b,d,?_,?_,?_,?_⟩
  · intro i
    apply hp.hom_ext
    · unfold b
      rw [Category.assoc,hp.lift_fst,Category.assoc,d₁,Category.comp_id]
      exact congrArg (fun a : fieldSource F ⟶ X => a.left) (hu i)
    · unfold b
      rw [Category.assoc,hp.lift_snd,Category.assoc,d₂,Category.comp_id]
      exact congrArg (fun a : fieldSource F ⟶ X => a.left) (hv i)
  · intro i
    exact hglobal _ (u i) (v i) (b i) (hp.lift_fst _ _ _) (hp.lift_snd _ _ _)
  · intro i
    change dualFieldZero F ≫ ((u i ≫ morph) * (v i ≫ morph)⁻¹) = _
    rw [MonObj.comp_mul,GrpObj.comp_inv,← Category.assoc _ (u i) morph,hu,← Category.assoc _ (v i) morph,hv]
    exact mul_inv_cancel _
  · have sum (a : dualFieldSource F ⟶ Y) :
        ∑ i, (Additive.ofMul ((a ≫ π i) ≫ morph) : schemePoints A.variety (dualFieldSource F)) =
          Additive.ofMul (a ≫ f) := by
      have h' := congrArg (restrictPoints A.variety a) hf
      rw [map_sum] at h'
      simp only [Category.assoc]
      exact h'.symm
    unfold d u v
    rw [Finset.sum_sub_distrib,sum,sum]
    change ((y ≫ f) * ((ρ ≫ x) ≫ f)⁻¹).left = _
    rw [Category.assoc]
    exact he

end Q484.Curve
