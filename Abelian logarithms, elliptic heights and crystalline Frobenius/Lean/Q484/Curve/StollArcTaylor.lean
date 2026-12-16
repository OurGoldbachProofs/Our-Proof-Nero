import Q484.Curve.StollArcFraction
import Q484.Curve.StollTaylorRemainder
import Q484.Curve.StollDVRRemainder

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Filter Topology
attribute [local instance] sectionAlgebra Lie.localAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {k K : Type} [Field k] [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [Algebra k K]

private theorem stollArcExpansion {A R : Type} [CommRing A] [CommRing R] [Algebra k A] [Algebra k R]
    (g : A →ₐ[k] R) (inj : Function.Injective g)
    (f : K → A →ₐ[k] K)
    (frac : ∀ s : R, ∃ a b : A, s * g b = g a ∧ f 0 b ≠ 0)
    (analytic : ∀ a, AnalyticAt K (fun z => f z a) 0)
    (t : A) (ht : (fun z => f z t) =ᶠ[𝓝 0] fun z => z)
    (r : A) (c : ℕ → k) (n : ℕ)
    (rem : ∃ s : R, g r = (∑ i ∈ Finset.range (n+1), algebraMap k R (c i) * g t ^ i)
      + g t ^ (n+1) * s) :
    localIntegralTaylor (fun z => f z r) n = algebraMap k K (c n) := by
  obtain ⟨s,hs⟩ := rem
  obtain ⟨a,b,hab,hb⟩ := frac s
  have he : r*b = (∑ i ∈ Finset.range (n+1), algebraMap k A (c i) * t ^ i) * b
      + t ^ (n+1) * a := by
    apply inj
    simp only [map_mul,map_add,map_sum,map_pow,AlgHom.commutes]
    rw [hs,add_mul,mul_assoc (g t ^ (n+1)),hab]
  refine stollTaylorRemainder (fun z => f z r) (fun z => f z a / f z b)
    (fun i => algebraMap k K (c i)) n (analytic r) ((analytic a).div (analytic b) hb) ?_
  filter_upwards [ht,(analytic b).continuousAt.eventually_ne hb] with z hz hzb
  have hv := congrArg (f z) he
  change f z t = z at hz
  simp only [map_mul,map_add,map_sum,map_pow,AlgHom.commutes,hz] at hv
  apply mul_right_cancel₀ hzb
  rw [add_mul,mul_assoc (z ^ (n+1)),div_mul_cancel₀ _ hzb]
  exact hv

theorem stollArcTaylor (C : Over (Spec (.of k))) [IsIntegral C.left]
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
    (r : Γ(C.left,U)) (n : ℕ) :
    localIntegralTaylor (fun z => sectionValue U r (y z).left (hy z)) n =
      algebraMap k K (PowerSeries.coeff n (expand (C.left.presheaf.germ U (pointSupport C x) hx r))) := by
  subst π
  exact stollArcExpansion (stollArcGerm C x U hx) (stollArcGermInjective C x U hx)
    (fun z => ambientEval U (y z) (hy z)) (stollArcFraction C x U hU hx y hy h0)
    analytic t ht r (fun i => PowerSeries.coeff i (expand (stollArcGerm C x U hx r))) n
    (stollDVRRemainder_exists _ irr expand param _ n)

end Q484.Curve
