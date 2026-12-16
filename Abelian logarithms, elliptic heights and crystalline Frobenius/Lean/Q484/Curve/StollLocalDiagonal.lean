import Q484.Curve.StollFieldTrdeg
import Q484.Curve.StollDiagonalCompare
import Q484.Curve.StollDiagonalExistence
import Q484.Curve.StollDiagonalRescale
import Q484.Curve.StollParameterNonzero
import Q484.Curve.StollGenericCoordinates

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
attribute [local instance] Lie.localAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    (C : Over (Spec (.of k))) [IsIntegral C.left] [LocallyOfFiniteType C.hom]
local notation "FF" => C.left.functionField

theorem stollLocalDiagonal [Algebra k FF]
    [∀ x : fieldSource k ⟶ C, IsScalarTower k (stollStalk C x) FF]
    (dim : topologicalKrullDim C.left ≤ 1)
    (x : fieldSource k ⟶ C) (π : stollStalk C x) (irr : Irreducible π)
    (A : AbelianVariety k) {n : ℕ} (chart : A.parameters (Fin n)) (good : A.goodParameters chart)
    (f : C ⟶ A.variety) (U : C.left.Opens) [Nonempty U] (t : Γ(C.left,U))
    (δ : Derivation k FF FF) (ht : δ (C.left.germToFunctionField U t) = 1)
    (z : Fin n → FF)
    (hP : letI : Algebra Γ(C.left,U) FF := (C.left.germToFunctionField U).hom.toAlgebra
      IsMapDifferential C U t A chart f (diagonalForms (F := k) (C.left.germToFunctionField U t) z))
    (u : Fin n → stollStalk C x)
    (hu : ∀ j, algebraMap (stollStalk C x) FF (u j) =
      (δ (algebraMap (stollStalk C x) FF π))⁻¹ * z j) :
    ∃ (V : C.left.Opens) (_ : Nonempty V) (s : Γ(C.left,V)),
      C.left.germToFunctionField V s = algebraMap (stollStalk C x) FF π ∧
      ∃ (Z : Scheme.{0}) (p q : Z ⟶ C.left) (diff : Z ⟶ A.variety.left)
        (Δ : C.left ⟶ Z), IsPullback p q C.hom C.hom ∧
        Δ ≫ p = 𝟙 _ ∧ Δ ≫ q = 𝟙 _ ∧
        (∀ (T : Over (Spec (.of k))) (v w : T ⟶ C) (b : T.left ⟶ Z),
          b ≫ p = v.left → b ≫ q = w.left →
          b ≫ diff = ((v ≫ f) * (w ≫ f)⁻¹).left) ∧
        ∃ (W : Z.Opens) (hp : W ≤ p ⁻¹ᵁ V) (hq : W ≤ q ⁻¹ᵁ V)
          (hD : W ≤ diff ⁻¹ᵁ chart.U) (hΔ : V ≤ Δ ⁻¹ᵁ W) (r : Fin n → Γ(Z,W)),
          (∀ i, diff.appLE chart.U W hD (chart.coord i) =
            (p.appLE V W hp s - q.appLE V W hq s) * r i) ∧
          ∀ i, C.left.germToFunctionField V (Δ.appLE W V hΔ (r i)) =
            algebraMap (stollStalk C x) FF (u i) := by
  obtain ⟨V,hne,hV,s,E,w,hs,he,hQ⟩ := stollDiagonalExistence C dim _
    (stollIrreducibleNonconstant k FF π irr) A chart good f
  have e := stollDiagonalCompare C x A chart f U t V s _ _ hP hQ
  letI : Algebra Γ(C.left,V) FF := (C.left.germToFunctionField V).hom.toAlgebra
  obtain ⟨Z,p,q,diff,Δ,hpb,d₁,d₂,hglobal,W,hp,hq,hD,hΔ,r,hr,hw⟩ :=
    stollGenericCoordinates C V s A chart f w E he hQ
  refine ⟨V,hne,s,hs,Z,p,q,diff,Δ,hpb,d₁,d₂,hglobal,W,hp,hq,hD,hΔ,r,hr,fun i => ?_⟩
  have hn : δ (algebraMap (stollStalk C x) FF π) ≠ 0 := by
    intro h
    have htr := stollIrreducibleNonconstant k FF π irr
    exact (stollParameterNonzero (stollFieldTrdeg C dim V hV) δ _ ht _ htr) h
  rw [← hs] at hn
  exact (hw i).symm.trans ((stollDiagonalRescale _ _ z w δ ht hn e i).trans
    (by rw [hs,hu]))

end Q484.Curve
