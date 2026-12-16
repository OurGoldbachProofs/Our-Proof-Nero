import Q484.AddChange.Universal
import Q484.AddChange.Preimage
import Q484.AddChange.Flatten
import Q484.AddChange.Regular
import Q484.AddSection.Vector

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

include he hs hV in
theorem coordinates (f : Γ(E.total.left,V)) :
    ∃ Q : MvPolynomial (I ⊕ Fin E.degree) K, ∀ (L : Type) [Field L] [Algebra K L]
      (b : E.ambientPoints L) (hi : (E.project _ b).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K i)
      (hb : b.toMul.left (⊥ : PrimeSpectrum L) ∈ V),
      MvPolynomial.aeval (Sum.elim
        ((ambientEval _ (E.project _ b).toMul hi) ∘ ratios A e (fun _ => i) 0)
        (vectorAt E b (sectionValueAt E e s i (E.project _ b) hi))) Q =
      ambientEval V b.toMul hb f := by
  obtain ⟨u,q,hu,huv⟩ := universal E e i (s i) (hs i)
  have hm := (standard_preimage_of_le E e i u q hu V hV).ge
  obtain ⟨Q,hQ⟩ := flatten (K := K) (ratios A e (fun _ => i) 0)
    (chartGen A.variety e he i) (regularPull u V hm f)
  refine ⟨Q, ?_⟩
  intro L _ _ b hi hb
  let φ := ambientEval _ (E.project _ b).toMul hi
  let a := sectionValueAt E e s i (E.project _ b) hi
  let z := vectorAt E b a
  have ha : E.project _ a = E.project _ b := sectionValueAt_project E e s hs i _ hi
  have hpt : chartPull (fiberEval φ z) ≫ u = b.toMul := by
    apply Additive.ofMul.injective
    rw [huv]
    change E.ambientKernel L (vectorAt E b a) + a = b
    rw [vectorAt_spec E b a ha.symm, sub_add_cancel]
  refine (hQ φ z).trans ?_
  refine (regularPull_eval u V hm f (fiberEval φ z)).trans ?_
  simp only [hpt]

end Q484.AddChange
