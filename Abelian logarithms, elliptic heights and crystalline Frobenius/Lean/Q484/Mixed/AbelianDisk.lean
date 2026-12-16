import Q484.Geometry.LogLinear

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open Q484.Geometry
attribute [local instance] VectorExtension.ambientTopology
variable {K L : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A)

set_option maxHeartbeats 1500000 in
/-- One positive multiple works for every later multiple. Choose an open
subgroup inside the image on which the logarithm recovers the parameter. -/
theorem abelianDisk (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] [CompleteSpace L]
    {d : ℕ} (C : E.parameters (Fin d)) (good : E.goodParameters C)
    (log : E.points →+ (Fin d → L)) (hn : E.normalizedLog p C log)
    (R : E.points)
    (exp : (Fin d → L) → E.ambientPoints L)
    (he : ContinuousAt exp 0) (h0 : exp 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : (Fin d → L) × (Fin d → L)), exp (z.1 + z.2) = exp z.1 + exp z.2)
    (hder : HasFDerivAt (E.ambientCoord C ∘ exp) (ContinuousLinearMap.id L (Fin d → L)) 0)
    (han : AnalyticAt L (E.ambientCoord C ∘ exp) 0)
    (W : Set (Fin d → L)) (hw : W ∈ 𝓝 0) :
    ∃ m : ℕ, 0 < m ∧ ∀ a : ℕ, m ∣ a → log (a • R) ∈ W ∧
      exp (log (a • R)) = restrictPoints E.total (fieldPointArrow K L) (a • R) := by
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
  obtain ⟨H,ho,hs⟩ := E.regular_open_subgroup_basis p L C good _ him
  obtain ⟨m,hm,hR⟩ := E.cover_open_subgroup p H ho R
  refine ⟨m,hm,?_⟩
  rintro a ⟨k,rfl⟩
  have hr : i ((m * k) • R) ∈ H := by
    rw [map_nsmul, mul_comm m k, mul_smul]
    exact H.nsmul_mem hR k
  obtain ⟨z,⟨hwz,hz⟩,heq⟩ := hs hr
  have eql : log ((m * k) • R) = z := hz _ heq.symm
  rw [eql]
  exact ⟨hwz,heq⟩

end Q484.Mixed
