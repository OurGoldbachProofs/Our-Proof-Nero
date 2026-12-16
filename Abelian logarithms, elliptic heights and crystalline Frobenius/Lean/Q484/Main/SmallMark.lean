import Q484.Main.ExpRelation
import Q484.Main.LocalDivisions
import Q484.Geometry.LogLinear

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
open Q484.Geometry MvPolynomial
attribute [local instance] VectorExtension.ambientTopology
variable {K L : Type} [Field K] [NumberField K] [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] {A : AbelianVariety K} (E : VectorExtension A)
set_option maxHeartbeats 1500000

/-- The marked multiple is fixed before all levels. The division
formula holds simultaneously on the whole p-integral scalar disk. -/
theorem small_mark (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] [CompleteSpace L]
    {d : ℕ} (C : E.parameters (Fin d)) (good : E.goodParameters C)
    (log : E.points →+ (Fin d → L)) (hn : E.normalizedLog p C log)
    (R : E.points) (dense : ∀ a : ℕ, 0 < a → DenseRange (fun m : ℤ => pointSupport A.variety
      (m • E.project (fieldSource K) (a • R)).toMul))
    (f : MvPolynomial (Fin d) ℚ) (hf : f ≠ 0) (hz : aeval (log R) f = 0)
    (exp : (Fin d → L) → E.ambientPoints L)
    (he : ContinuousAt exp 0) (h0 : exp 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : (Fin d → L) × (Fin d → L)), exp (z.1 + z.2) = exp z.1 + exp z.2)
    (hder : HasFDerivAt (E.ambientCoord C ∘ exp) (ContinuousLinearMap.id L (Fin d → L)) 0)
    (han : AnalyticAt L (E.ambientCoord C ∘ exp) 0)
    (W : Set (Fin d → L)) (hw : W ∈ 𝓝 0) :
    ∃ (P : E.points) (g : MvPolynomial (Fin d) ℚ),
      DenseRange (fun m : ℤ => pointSupport A.variety
        (m • E.project (fieldSource K) P).toMul) ∧
      g ≠ 0 ∧ aeval (log P) g = 0 ∧
      exp (log P) = restrictPoints E.total (fieldPointArrow K L) P ∧
      (∀ t : L, ‖t‖ ≤ 1 → t • log P ∈ W) ∧
      ∀ N : ℕ, ¬ p ∣ N →
        N • exp ((N : L)⁻¹ • log P) = restrictPoints E.total (fieldPointArrow K L) P ∧
        ∀ j : ℕ, exp (((j : L) / (N : L)) • log P) = j • exp ((N : L)⁻¹ • log P) := by
  have hd := local_divisions (L := L) p exp h0 ha W hw
  obtain ⟨a,_,⟨ht,hN⟩,heq,hden,g,hg,hze⟩ :=
    exp_relation E p C good log hn R dense f hf hz exp he h0 ha hder han _ hd
  refine ⟨a • R,g,hden,hg,hze,heq,ht,?_⟩
  intro N h
  exact ⟨(hN N h).1.trans heq,(hN N h).2⟩

end Q484.Main
