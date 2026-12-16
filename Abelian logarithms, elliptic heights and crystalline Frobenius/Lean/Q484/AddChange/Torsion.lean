import Q484.AddChange.Bounds
import Q484.AddBounds.Restriction
import Q484.AddSection.FiniteTorsion

open Q484.AddBounds
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
variable {K I D : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (i : I) (V : E.total.left.Opens) (hV : E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i) ≤ V)

include he hV in
theorem torsion_bounds [NumberField K] [Fintype I] [Finite D]
    (f : D → Γ(E.total.left,V)) (p : ℕ) [Fact p.Prime]
    (L : Type) [NormedField L] [NormedAlgebra ℚ_[p] L] [Algebra K L]
    (c : ℝ) (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ (T : E.ambientPoints L) (a : MaxChart e (E.project _ T))
      (n : ℕ), ¬ p ∣ n → n • T = 0 → c ≤ ‖a.coord i‖ →
      ∃ hb : T.toMul.left (⊥ : PrimeSpectrum L) ∈ V,
        ∀ j, ‖ambientEval V T.toMul hb (f j)‖ ≤ B := by
  have hu : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  obtain ⟨s,hs,hz⟩ := standardSections E e
  obtain ⟨v,t,ht,hv⟩ := finitePlace_restriction K p L
  obtain ⟨d,_,B,_,hb,_,_,h⟩ := fixed_bounds E e he s hs hz i V hV f
  obtain ⟨U,hU,_,herr⟩ := standard_vector_power E e he s hs
  let R := max (max 1 (U v ^ t)) c⁻¹
  have hr : 1 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hrp := zero_lt_one.trans_le hr
  have hbp := zero_lt_one.trans_le (hb v)
  refine ⟨(B v)^t * R^d, by positivity, ?_⟩
  intro T a n hpn hT hlow
  apply h v t ht L hv T a R hr
  · exact (inv_mul_cancel₀ hc.ne').symm.le.trans
      (mul_le_mul (le_max_right _ _) hlow hc.le hrp.le)
  · exact (chart_padic_torsion E e s hz p
      (Real.rpow_nonneg (zero_le_one.trans (hU v)) _) (herr v t ht L hv) T a n hT hpn).trans
      ((le_max_right _ _).trans (le_max_left _ _))

end Q484.AddChange
