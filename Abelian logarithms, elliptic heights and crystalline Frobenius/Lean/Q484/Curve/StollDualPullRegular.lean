import Q484.Curve.StollDualStalkCoeff
import Q484.Curve.StollDualConst
import Q484.Curve.StollRegularDiagonal
import Q484.Curve.StollGenericCoordinates

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry
attribute [local instance] Lie.localAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
set_option Elab.async false
variable {k : Type} [Field k] [IsAlgClosed k]
    (C : Over (Spec (.of k))) [IsIntegral C.left] [IsProper C.hom]
local notation "Pts" => (fieldSource k ⟶ C)
local notation "FF" => C.left.functionField

theorem stollDualPullRegular [Algebra k FF]
    [∀ x : Pts, IsDiscreteValuationRing (stollStalk C x)]
    [∀ x : Pts, IsScalarTower k (stollStalk C x) FF]
    (hxC : topologicalKrullDim C.left ≤ 1)
    (π : ∀ x : Pts, stollStalk C x) (irr : ∀ x, Irreducible (π x))
    (R : Pts →₀ ℤ) (a : Pts → FFˣ) (ord : ∀ x, stollPrincipal C hxC π irr (a x) x = R x)
    (D : ∀ x : Pts, Derivation k (stollStalk C x) (stollStalk C x))
    (δ : Derivation k FF FF)
    (eq : ∀ x r, algebraMap (stollStalk C x) FF (D x r) = (a x).val * δ (algebraMap (stollStalk C x) FF r))
    (A : AbelianVariety k) {n : ℕ} (chart : A.parameters (Fin n)) (f : C ⟶ A.variety)
    (U : C.left.Opens) [Nonempty U] [Algebra Γ(C.left,U) FF]
    (ha : ∀ s : Γ(C.left,U), algebraMap Γ(C.left,U) FF s = C.left.germToFunctionField U s)
    (t : Γ(C.left,U)) (ht : δ (algebraMap Γ(C.left,U) FF t) = 1)
    (z : Fin n → FF) (hdiff : IsMapDifferential C U t A chart f
      (diagonalForms (F := k) (algebraMap Γ(C.left,U) FF t) z)) :
    ∀ i, z i ∈ stollSections C π irr R := by
  obtain ⟨Z,π₁,π₂,diff,Δ,hpb,d₁,d₂,hglobal,W,hp,hq,hD,hΔ,r,hr,hz⟩ :=
    stollGenericCoordinates C U t A chart f z δ ht hdiff
  have hconst := stollDualConst C A f Z π₁ π₂ Δ diff d₁ d₂ hglobal chart
  intro i
  refine stollRegularDiagonal C hxC π irr R a ord (z i) ?_
  intro x
  obtain ⟨u,h⟩ := stollDualStalkCoeff C x (D x) ((a x).val • δ) (eq x)
    Z π₁ π₂ Δ hpb d₁ d₂ diff U chart.U W hp hq hD hΔ t (r i) (chart.coord i) (hr i) hconst
  refine ⟨u,?_⟩
  change algebraMap (stollStalk C x) FF u = ((a x).val * δ (C.left.germToFunctionField U t)) *
    C.left.germToFunctionField U (Δ.appLE W U hΔ (r i)) at h
  have ht' : δ (C.left.germToFunctionField U t) = 1 := (congrArg δ (ha t).symm).trans ht
  have hz' : C.left.germToFunctionField U (Δ.appLE W U hΔ (r i)) = z i :=
    (ha _).symm.trans (hz i).symm
  exact h.trans (congrArg₂ (· * ·) ((congrArg ((a x).val * ·) ht').trans (mul_one _)) hz')

end Q484.Curve
