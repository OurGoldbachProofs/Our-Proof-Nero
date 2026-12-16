import Q484.Geometry.LogLinear

namespace Q484.Curve
open Q484.Geometry Filter Topology AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
attribute [local instance] VectorExtension.ambientTopology

variable {K L : Type} [Field K] [NontriviallyNormedField L] [CompleteSpace L]
  [CharZero L] [Algebra K L] {d : ℕ} {A : AbelianVariety K}
  (E : VectorExtension A) (C : E.parameters (Fin d))
  (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
  {P : Type} [AddCommGroup P]

set_option maxHeartbeats 1200000 in
theorem normalized_chart_identity (good : E.goodParameters C)
    (i : P →+ E.ambientPoints L) (log : P →+ (Fin d → L))
    (hn : ∀ x, ParameterLimit (K := L) p (E.ambientCoord C ∘ i) x (log x)) :
    ∃ F : (Fin d → L) → (Fin d → L),
      HasFDerivAt F (ContinuousLinearMap.id L (Fin d → L)) 0 ∧
      ∀ᶠ y in 𝓝 (0 : E.ambientPoints L), ∀ x, i x = y → F (log x) = E.ambientCoord C y := by
  obtain ⟨exp, he, h0, ha, hd, han⟩ := E.local_exp_all p L C good
  obtain ⟨_, ultra, hc, integral⟩ := local_norm p L
  obtain ⟨s,_,hs0,hst,hts,_,_⟩ := Q484.Local.ambientInverse p E C ultra good
  have ht0 : E.ambientCoord C (0 : E.ambientPoints L) = 0 := by
    simpa only [hs0] using hts.self_of_nhds
  have hdom : (0 : E.ambientPoints L).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U := by
    rw [← map_zero (restrictPoints E.total (fieldPointArrow K L))]
    change (0 : E.points).toMul.left ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) ∈ C.U
    rw [Subsingleton.elim ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) (⊥ : PrimeSpectrum K)]
    exact C.he
  have hinj : ∃ U ∈ 𝓝 (0 : E.ambientPoints L), Set.InjOn (E.ambientCoord C) U := by
    refine ⟨{y | s (E.ambientCoord C y) = y}, hst, ?_⟩
    intro y hy z hz e
    exact Eq.trans (Eq.symm hy) ((congrArg s e).trans hz)
  have hv := logarithm_on_local_exp p (Fact.out : p.Prime).pos hc integral i exp h0 ha
    (E.ambientCoord C) ht0 _ hd log hn
  have him := local_exp_image exp (E.ambientCoord C) he h0
    (E.ambientCoord_continuousAt C 0 hdom) ht0 hinj (han C) hd _ hv
  refine ⟨_, hd, ?_⟩
  filter_upwards [him] with y hy
  obtain ⟨z,hz,rfl⟩ := hy
  intro x hx
  rw [hz x hx]
  rfl

theorem translated_log_deriv (good : E.goodParameters C)
    (i : P →+ E.ambientPoints L) (log : P →+ (Fin d → L))
    (hn : ∀ x, ParameterLimit (K := L) p (E.ambientCoord C ∘ i) x (log x))
    (x : L → P) (z : L) (hf : DifferentiableAt L (log ∘ x) z)
    (hc : Tendsto (fun y => i (x y - x z)) (𝓝 z) (𝓝 0)) :
    HasDerivAt (fun y => E.ambientCoord C (i (x y - x z))) (deriv (log ∘ x) z) z := by
  obtain ⟨F,hd,he⟩ := normalized_chart_identity E C p good i log hn
  have hd' : HasFDerivAt F (ContinuousLinearMap.id L (Fin d → L))
      ((log ∘ x) z - (log ∘ x) z) := by rw [sub_self]; exact hd
  have h := hd'.comp_hasDerivAt z (hf.hasDerivAt.sub_const ((log ∘ x) z))
  apply h.congr_of_eventuallyEq
  filter_upwards [hc.eventually he] with y hy
  simpa only [map_sub, Function.comp_apply] using (hy (x y - x z) rfl).symm

end
end Q484.Curve
