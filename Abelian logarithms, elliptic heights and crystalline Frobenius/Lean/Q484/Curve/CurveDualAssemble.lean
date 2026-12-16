import Q484.Curve.CurveDualSection
import Q484.Curve.DualTarget

namespace Q484.Curve
open AlgebraicGeometry CategoryTheory Q484.Geometry Q484.Local Q484.TangentBase Q484.Rank
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra

variable {F : Type} [Field F] {g : ℕ} {A : AbelianVariety F}

set_option maxHeartbeats 2000000 in
theorem curve_dual_assemble
    (X : Over (Spec (.of F))) (U : X.left.Opens)
    (Z : Scheme.{0}) (W : Z.Opens) (Δ : X.left ⟶ Z) (hΔ : U ≤ Δ ⁻¹ᵁ W)
    (C : A.parameters (Fin g)) (good : A.goodParameters C) (hC : IsAffineOpen C.U)
    (diff : Z ⟶ A.variety.left) (hD : W ≤ diff ⁻¹ᵁ C.U)
    (x : Fin g → (fieldSource F ⟶ X)) (hx : ∀ i, pointSupport X (x i) ∈ U)
    (full : ∀ q : DualPoint A.variety A.origin,
      ∃ (b : Fin g → (Spec (.of (DualNumber F)) ⟶ Z))
        (d : Fin g → schemePoints A.variety (dualFieldSource F)),
        (∀ i, dualZeroSection F ≫ b i = (x i).left ≫ Δ) ∧
        (∀ i, b i ≫ diff = (d i).toMul.left) ∧
        (∀ i, dualFieldZero F ≫ (d i).toMul = A.origin) ∧
        (∑ i, d i).toMul.left = q.val) :
    ∃ ev : Fin g → Γ(X.left,U) →ₐ[F] F,
      ∀ w : Fin g → F, ∃ v : Fin g → Γ(Z,W) →+* DualNumber F,
        (∀ i a, (v i a).fst = ev i (Δ.appLE W U hΔ a)) ∧
        (∀ j, ∑ i, (v i (diff.appLE C.U W hD (C.coord j))).snd = w j) := by
  refine ⟨fun i => curvePointEval X U (x i) (hx i),?_⟩
  intro w
  let t := (lieParameterEquiv A C good).symm w
  let q := tangentEquiv A.variety A.origin t
  obtain ⟨b,d,hb,hd,h0,hs⟩ := full q
  choose v hv hv' using fun i => curveDualSection X U (x i) (hx i) Z W Δ hΔ (b i) (hb i)
  refine ⟨v,hv,?_⟩
  have inside (p : Spec (.of (DualNumber F)) ⟶ A.variety.left)
      (hp : dualZeroSection F ≫ p = A.origin.left) : ⊤ ≤ p ⁻¹ᵁ C.U := by
    have hr : Set.range p ⊆ C.U := by
      apply dual_open_range
      rw [hp]
      rintro _ ⟨u,rfl⟩
      rw [show u = (⊥ : PrimeSpectrum F) from Subsingleton.elim _ _]
      exact C.he
    exact fun z _ => hr (Set.mem_range_self z)
  have hi (i) := inside (d i).toMul.left
    (congrArg (fun e : fieldSource F ⟶ A.variety => e.left) (h0 i))
  have hall := inside (∑ i, d i).toMul.left (by rw [hs]; exact q.property.1)
  intro j
  refine Eq.trans ?_ ((curve_dual_sum A C hC d h0 hi hall j).symm.trans ?_)
  · apply Finset.sum_congr rfl
    intro i _
    have hbi : ⊤ ≤ (b i ≫ diff) ⁻¹ᵁ C.U := by rw [hd]; exact hi i
    rw [hv' i _ diff C.U hD hbi]
    have eq (p r : Spec (.of (DualNumber F)) ⟶ A.variety.left) (e : p = r)
        (hp : ⊤ ≤ p ⁻¹ᵁ C.U) (hr : ⊤ ≤ r ⁻¹ᵁ C.U) :
        curveDualEval C.U p hp = curveDualEval C.U r hr := by subst r; rfl
    rw [eq _ _ (hd i) hbi (hi i)]
  · have hh := inside q.val q.property.1
    have eq (p : Spec (.of (DualNumber F)) ⟶ A.variety.left) (e : p = q.val)
        (hp : ⊤ ≤ p ⁻¹ᵁ C.U) : curveDualEval C.U p hp = curveDualEval C.U q.val hh := by
      subst p
      rfl
    rw [eq _ hs hall]
    refine (congrArg TrivSqZeroExt.snd (tangentPoint_section t C.U hC C.he hh (C.coord j))).trans ?_
    exact congrFun ((lieParameterEquiv A C good).apply_symm_apply w) j

end Q484.Curve
