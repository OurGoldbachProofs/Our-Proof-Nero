import Q484.Geometry.AmbientGroup
import Q484.Geometry.GlobalCover
import Q484.Geometry.LocalExpAll
import Q484.Geometry.LocalExpImage
import Q484.Geometry.LocalExpLimit

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Geometry.VectorExtension
noncomputable section
attribute [local instance] ambientTopology

variable {K L : Type} [Field K] [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {d b : ℕ}
    (C : E.parameters (Fin d)) (good : E.goodParameters C)
    (B : E.parameters (Fin b))

variable [CharZero L] [CompleteSpace L] [CharZero K] [Algebra.IsAlgebraic ℚ K]

set_option maxHeartbeats 1500000 in
include good in
theorem stoll_log_closure (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (log : E.points →+ (Fin d → L)) (hn : E.normalizedLog p C log)
    (S : Set E.points) (x : E.points)
    (hx : restrictPoints E.total (fieldPointArrow K L) x ∈
      closure (restrictPoints E.total (fieldPointArrow K L) '' S)) :
    log x ∈ closure (log '' S) := by
  letI := ambientTopologicalAddGroup L E
  obtain ⟨exp,he,h0,ha,hder,han⟩ := E.local_exp_all p L C good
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
  apply mem_closure_iff.mpr
  intro U hU hxu
  have hu : ∀ᶠ z in 𝓝 (0 : Fin d → L), z + log x ∈ U :=
    (continuousAt_id.add continuousAt_const).eventually
      (hU.mem_nhds (show (0 : Fin d → L) + log x ∈ U by simpa using hxu))
  have him := local_exp_image exp (E.ambientCoord C) he h0
    (E.ambientCoord_continuousAt C 0 hdom) ht0 hinj (han C) hder _ (hv.and hu)
  have hc' : ContinuousAt (fun y => y - i x) (i x) := continuousAt_id.sub continuousAt_const
  have ht : Tendsto (fun y => y - i x) (𝓝 (i x)) (𝓝 0) := by simpa only [sub_self] using hc'.tendsto
  have hr := ht him
  obtain ⟨V,hV,ho,hm⟩ := mem_nhds_iff.mp hr
  obtain ⟨y,hy,⟨a,ha',rfl⟩⟩ := mem_closure_iff.mp hx V ho hm
  obtain ⟨z,⟨hz,hz'⟩,eq⟩ := hV hy
  have h : log (a - x) = z := hz _ (by rw [map_sub]; exact eq.symm)
  rw [map_sub] at h
  exact ⟨log a,by simpa only [← h,sub_add_cancel] using hz',⟨a,ha',rfl⟩⟩

end
end Q484.Geometry.VectorExtension

