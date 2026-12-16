import Q484.Main.SmallRelation
import Q484.Geometry.LogLinear

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
open Q484.Geometry MvPolynomial
attribute [local instance] VectorExtension.ambientTopology
variable {K L : Type} [Field K] [NumberField K] [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] {A : AbelianVariety K} (E : VectorExtension A)
set_option maxHeartbeats 1500000

/-- In the chosen local exponential, the logarithm of a positive
multiple can be put in any prescribed neighbourhood. -/
theorem exp_relation (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] [CompleteSpace L]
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
    ∃ a : ℕ, 0 < a ∧ log (a • R) ∈ W ∧
      exp (log (a • R)) = restrictPoints E.total (fieldPointArrow K L) (a • R) ∧
      DenseRange (fun m : ℤ => pointSupport A.variety
        (m • E.project (fieldSource K) (a • R)).toMul) ∧
      ∃ g : MvPolynomial (Fin d) ℚ, g ≠ 0 ∧ aeval (log (a • R)) g = 0 := by
  let i := restrictPoints E.total (fieldPointArrow K L)
  obtain ⟨_,ultra,hc,integral⟩ := local_norm p L
  obtain ⟨s,_,hs0,hst,hts,_,_⟩ := Q484.Local.ambientInverse p E C ultra good
  have ht0 : E.ambientCoord C (0 : E.ambientPoints L) = 0 := by
    simpa only [hs0] using hts.self_of_nhds
  have hdom : (0 : E.ambientPoints L).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U := by
    rw [← map_zero i]
    change (0 : E.points).toMul.left ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) ∈ C.U
    rw [Subsingleton.elim ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) (⊥ : PrimeSpectrum K)]
    exact C.he
  have hinj : ∃ U ∈ 𝓝 (0 : E.ambientPoints L), Set.InjOn (E.ambientCoord C) U := by
    refine ⟨{y | s (E.ambientCoord C y) = y}, hst, ?_⟩
    intro y hy z hz e
    exact Eq.trans (Eq.symm hy) ((congrArg s e).trans hz)
  have hnorm : ∀ y, ParameterLimit (K := L) p (E.ambientCoord C ∘ i) y (log y) := by
    rw [show E.ambientCoord C ∘ i = E.parameterValues C from funext (E.ambientCoord_extend C)]
    exact hn
  have hv := logarithm_on_local_exp p (Fact.out : p.Prime).pos hc integral i exp h0 ha
    (E.ambientCoord C) ht0 _ hder log hnorm
  have him := local_exp_image exp (E.ambientCoord C) he h0
    (E.ambientCoord_continuousAt C 0 hdom) ht0 hinj han hder _ (inter_mem hw hv)
  obtain ⟨a,ha,hr,hd,hg⟩ := small_relation E p C good log R dense f hf hz _ him
  obtain ⟨z,⟨hwz,hz'⟩,heq⟩ := hr
  have eql : log (a • R) = z := hz' _ heq.symm
  exact ⟨a,ha,eql.symm ▸ hwz,by rw [eql]; exact heq,hd,hg⟩

end Q484.Main
