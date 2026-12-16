import Q484.Curve.StollArcStalkTaylor
import Q484.Curve.StollParameterTangent
import Q484.Curve.IntegralReparam

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Filter Topology
attribute [local instance] sectionAlgebra Lie.localAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {k K : Type} [Field k] [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [Algebra k K]

variable (C : Over (Spec (.of k))) [IsIntegral C.left]
    (x : fieldSource k ⟶ C) [IsDiscreteValuationRing (stollStalk C x)]
    (U : C.left.Opens) (hU : IsAffineOpen U) (hx : pointSupport C x ∈ U)
    (y : K → (Over.mk (fieldSpecMap k K) ⟶ C))
    (hy : ∀ z, (y z).left (⊥ : PrimeSpectrum K) ∈ U)
    (h0 : y 0 = fieldPointArrow k K ≫ x)
    (analytic : ∀ a, AnalyticAt K (fun z => sectionValue U a (y z).left (hy z)) 0)
    (t : Γ(C.left,U)) (ht : (fun z => sectionValue U t (y z).left (hy z)) =ᶠ[𝓝 0] fun z => z)
    (π : stollStalk C x) (irr : Irreducible π)
    (expand : stollStalk C x →ₐ[k] PowerSeries k) (param : expand π = PowerSeries.X)
    (htπ : C.left.presheaf.germ U (pointSupport C x) hx t = π)
    (V : C.left.Opens) (hxV : pointSupport C x ∈ V) (s : Γ(C.left,V)) (g : K → K)
    (hg : ∀ᶠ w in 𝓝 0, ∃ hw : (y w).left (⊥ : PrimeSpectrum K) ∈ V,
      g w = sectionValue V s (y w).left hw)

include hU h0 analytic ht irr param htπ hg

theorem stollArcSectionTaylor (n : ℕ) :
    localIntegralTaylor g n = algebraMap k K (PowerSeries.coeff n
      (expand (C.left.presheaf.germ V (pointSupport C x) hxV s))) := by
  obtain ⟨W,hxW,r,f,hr,_,hf,htay⟩ := stollArcStalkTaylor C x U hU hx y hy h0 analytic t ht
    π irr expand param htπ (C.left.presheaf.germ V (pointSupport C x) hxV s)
  have hx' : pointSupport C x ∈ V ⊓ W := ⟨hxV,hxW⟩
  have eq : C.left.presheaf.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op s =
      C.left.presheaf.map (homOfLE (inf_le_right : V ⊓ W ≤ W)).op r := by
    apply stollArcGermInjective C x (V ⊓ W) hx'
    exact (C.left.presheaf.germ_res_apply (homOfLE inf_le_left) _ hx' s).trans
      (hr.symm.trans (C.left.presheaf.germ_res_apply (homOfLE inf_le_right) _ hx' r).symm)
  have he : g =ᶠ[𝓝 0] f := by
    filter_upwards [hg,hf] with z hz hw
    obtain ⟨hv,ev⟩ := hz
    obtain ⟨hw,ew⟩ := hw
    have both : (y z).left (⊥ : PrimeSpectrum K) ∈ V ⊓ W := ⟨hv,hw⟩
    rw [ev,ew]
    exact (Q484.Main.eval_restrict (y z).left inf_le_left s both).symm.trans
      ((congrArg (fun a => sectionValue (V ⊓ W) a (y z).left both) eq).trans
        (Q484.Main.eval_restrict (y z).left inf_le_right r both))
  rw [localIntegralTaylor_congr he]
  exact htay n

theorem stollArcFirst :
    localIntegralTaylor g 1 = algebraMap k K
      (Lie.eval C x (stollParameterTangent C x expand (stollExpansionResidue C x expand))
        (C.left.presheaf.germ V (pointSupport C x) hxV s)) :=
  stollArcSectionTaylor C x U hU hx y hy h0 analytic t ht π irr expand param htπ V hxV s g hg 1

end Q484.Curve
