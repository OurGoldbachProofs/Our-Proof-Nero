import Q484.Curve.StollArcAtGeneric
import Q484.Curve.StollArcGeneric
import Q484.Curve.StollArcStalkTaylor
import Q484.Curve.StollLocalDiagonal
import Q484.Curve.StollDenseGerm
import Q484.Curve.IntegralGerm

namespace Q484.Curve
open Filter Topology CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
attribute [local instance] Lie.localAlgebra sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
variable {k K : Type} [Field k] [IsAlgClosed k] [CharZero k] [Countable k]
    [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra k K]
    (C : Over (Spec (.of k))) [IsIntegral C.left] [LocallyOfFiniteType C.hom]
local notation "FF" => C.left.functionField

theorem stollArcDerivativeTaylor [Algebra k FF]
    [∀ x : fieldSource k ⟶ C, IsScalarTower k (stollStalk C x) FF]
    (dim : topologicalKrullDim C.left ≤ 1)
    (x : fieldSource k ⟶ C) [IsDiscreteValuationRing (stollStalk C x)]
    (π : stollStalk C x) (irr : Irreducible π)
    (A : AbelianVariety k) {n : ℕ} (chart : A.parameters (Fin n)) (good : A.goodParameters chart)
    (f : C ⟶ A.variety) (U : C.left.Opens) [Nonempty U] (t : Γ(C.left,U))
    (δ : Derivation k FF FF) (ht : δ (C.left.germToFunctionField U t) = 1)
    (z : Fin n → FF)
    (hP : letI : Algebra Γ(C.left,U) FF := (C.left.germToFunctionField U).hom.toAlgebra
      IsMapDifferential C U t A chart f (diagonalForms (F := k) (C.left.germToFunctionField U t) z))
    (u : Fin n → stollStalk C x)
    (hu : ∀ j, algebraMap (stollStalk C x) FF (u j) =
      (δ (algebraMap (stollStalk C x) FF π))⁻¹ * z j)
    (expand : stollStalk C x →ₐ[k] PowerSeries k) (param : expand π = PowerSeries.X)
    (B : C.left.Opens) (hB : IsAffineOpen B) (hx : pointSupport C x ∈ B)
    (y : K → (Over.mk (fieldSpecMap k K) ⟶ C))
    (hy : ∀ w, (y w).left (⊥ : PrimeSpectrum K) ∈ B)
    (h0 : y 0 = fieldPointArrow k K ≫ x)
    (analytic : ∀ a, AnalyticAt K (fun w => sectionValue B a (y w).left (hy w)) 0)
    (b : Γ(C.left,B)) (hb : (fun w => sectionValue B b (y w).left (hy w)) =ᶠ[𝓝 0] fun w => w)
    (hbπ : C.left.presheaf.germ B (pointSupport C x) hx b = π)
    (g : K → Fin n → K) (hg : AnalyticAt K g 0)
    (hder : ∀ᶠ w in 𝓝 0, HasDerivAt (fun v => A.trivialExtension.ambientCoord chart
      (Additive.ofMul (y v ≫ f) - Additive.ofMul (y w ≫ f))) (deriv g w) w)
    (m : ℕ) (i : Fin n) :
    localIntegralTaylor (fun w => deriv g w i) m =
      algebraMap k K (PowerSeries.coeff m (expand (u i))) := by
  letI : Nonempty B := ⟨⟨_,hx⟩⟩
  obtain ⟨V,hV,s,hs,Z,p,q,diff,Δ,hpb,d₁,d₂,hglobal,W,hp,hq,hD,hΔ,r,hr,he⟩ :=
    stollLocalDiagonal C dim x π irr A chart good f U t δ ht z hP u hu
  obtain ⟨J,hJ,a,l,ha,hl,ev,coeff⟩ :=
    stollArcStalkTaylor C x B hB hx y hy h0 analytic b hb π irr expand param hbπ (u i)
  letI : Nonempty J := ⟨⟨_,hJ⟩⟩
  have hs' : C.left.germToFunctionField V s = C.left.germToFunctionField B b := by
    rw [hs,← hbπ,C.left.algebraMap_germ_eq_germToFunctionField hx b]
  have he' : C.left.germToFunctionField V (Δ.appLE W V hΔ (r i)) = C.left.germToFunctionField J a := by
    rw [he i,← ha,C.left.algebraMap_germ_eq_germToFunctionField hJ a]
  letI : Algebra.FiniteType k Γ(C.left,B) := curve_section_finite B hB
  obtain ⟨S,hS⟩ := (inferInstance : Algebra.FiniteType k Γ(C.left,B)).out
  have hc := eventually_continuous_sections (fun w => ambientEval B (y w) (hy w)) S hS
    (fun a _ => analytic a)
  have hfg : (fun w => deriv g w i) =ᶠ[𝓝 0] l := by
    refine stollDenseGerm (k := k) ?_ (hl.eventually_analyticAt.mono fun _ h => h.continuousAt) ?_
    swap
    · filter_upwards [hc,hb.eventually_nhds,ev,hder] with w hw hw' hw'' hwd htr
      obtain ⟨hj,ej⟩ := hw''
      have hgen := (stollArcGeneric C dim (y w) B (hy w) b (by rw [hw'.self_of_nhds]; exact htr)).1
      exact (stollArcAtGeneric C B hB y hy w hw hgen b hw' A chart f V s hs'
        Z p q diff Δ hpb d₁ d₂ hglobal W hp hq hD hΔ r hr i J hj a he' (deriv g w) hwd).trans ej.symm
    · filter_upwards [hg.deriv.eventually_analyticAt] with w hw
      exact (continuous_apply i).continuousAt.comp hw.continuousAt
  exact (congrFun (localIntegralTaylor_congr hfg) m).trans (coeff m)

end Q484.Curve
