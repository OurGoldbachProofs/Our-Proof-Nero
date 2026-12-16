import Q484.AddChange.Coordinates
import Q484.AddChange.Transition
import Q484.AddChange.Substitute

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
    (hs0 : ∀ i (u : fieldSource K ⟶ standardObject A e i),
      u ≫ standardMap A e i = 1 → u ≫ s i = 1)
    (i : I) (V : E.total.left.Opens) (hV : E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i) ≤ V)

variable [Fintype I] (f : D → Γ(E.total.left,V))

include he hs hs0 hV in
theorem presentation :
    ∃ T : ((Fin 3 → I) × D) → MvPolynomial ((I ⊕ Fin E.degree) ⊕ Fin 3 × I) K,
    ∀ (L : Type) [NormedField L] [Algebra K L] (b : E.ambientPoints L)
      (c : MaxChart e (E.project _ b)) (R : ℝ), 1 ≤ R → 1 ≤ R * ‖c.coord i‖ →
      ‖chartVector E e s b c‖ ≤ R →
      ∃ (hb : b.toMul.left (⊥ : PrimeSpectrum L) ∈ V) (a : Fin 3 → I)
        (u : ((I ⊕ Fin E.degree) ⊕ Fin 3 × I) → L), (∀ j, ‖u j‖ ≤ R) ∧
        ∀ j, MvPolynomial.aeval u (T (a,j)) = ambientEval V b.toMul hb (f j) := by
  obtain ⟨P,hP⟩ := transition E e he s hs hs0
  choose Q hQ using fun j => coordinates E e he s hs i V hV (f j)
  choose T hT using fun t : (Fin 3 → I) × D => substitute (fun k => P (t.1,k)) (Q t.2)
  refine ⟨T,?_⟩
  intro L _ _ b c R hR hsep hv
  have hi : (E.project _ b).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K i := by
    apply (c.normed.mem i).mp
    intro h
    rw [h, norm_zero, mul_zero] at hsep
    exact (not_le_of_gt zero_lt_one) hsep
  have hb : b.toMul.left (⊥ : PrimeSpectrum L) ∈ V := hV hi
  obtain ⟨a,z,hz,heq⟩ := hP L b c i hi R hR hsep
  let x := (ambientEval _ (E.project _ b).toMul hi) ∘ ratios A e (fun _ => i) 0
  refine ⟨hb,a,Sum.elim (Sum.elim x (chartVector E e s b c)) z,?_,?_⟩
  · rintro ((j|j)|j)
    · exact ratio_norm e _ c i hi R hsep j
    · exact (norm_le_pi_norm (chartVector E e s b c) j).trans hv
    · exact hz j
  · intro j
    refine (hT (a,j) L x (chartVector E e s b c) z).trans ?_
    have h := hQ j L b hi hb
    rw [funext heq] at h
    exact h

end Q484.AddChange
