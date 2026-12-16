import Q484.Rank.NonTorsionLog
import Q484.Geometry.LocalGrids

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Filter Topology Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj
attribute [local instance] VectorExtension.ambientTopology

variable {K L : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [Algebra K L]

set_option maxHeartbeats 1300000 in
theorem log_span_of_algebraic_inverse {A : AbelianVariety K} (E : VectorExtension A)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] {d : ℕ}
    (C : E.parameters (Fin d)) (good : E.goodParameters C)
    (log : E.points →+ (Fin d → L)) (hn : E.normalizedLog p C log)
    (lift : ∀ᶠ x in 𝓝 (0 : E.ambientPoints L),
      (∀ j, E.ambientCoord C x j ∈ Set.range (algebraMap K L)) →
        ∃ y : E.points, restrictPoints E.total (fieldPointArrow K L) y = x) :
    Submodule.span L (Set.range log) = ⊤ := by
  classical
  obtain ⟨exp,he,h0,ha,hder,han⟩ := VectorExtension.local_exp_all p L E C good
  let i := restrictPoints E.total (fieldPointArrow K L)
  obtain ⟨_,ultra,hc,integral⟩ := local_norm p L
  obtain ⟨s,_,hs0,_,hts,_,_⟩ := ambientInverse p E C ultra good
  have ht0 : E.ambientCoord C (0 : E.ambientPoints L) = 0 := by
    simpa only [hs0] using hts.self_of_nhds
  have hnorm : ∀ y, ParameterLimit (K := L) p (E.ambientCoord C ∘ i) y (log y) := by
    rw [show E.ambientCoord C ∘ i = E.parameterValues C from funext (E.ambientCoord_extend C)]
    exact hn
  have hv := logarithm_on_local_exp p (Fact.out : p.Prime).pos hc integral i exp h0 ha
    (E.ambientCoord C) ht0 _ hder log hnorm
  let g := E.ambientCoord C ∘ exp
  have hg : g 0 = 0 := by simp only [g,Function.comp_apply,h0,ht0]
  let idV := ContinuousLinearEquiv.refl L (Fin d → L)
  have h : HasStrictFDerivAt g (idV : (Fin d → L) →L[L] (Fin d → L)) 0 := by
    change HasStrictFDerivAt (E.ambientCoord C ∘ exp) (ContinuousLinearMap.id L _) 0
    rw [← hder.fderiv]
    exact (han C).hasStrictFDerivAt
  let w := h.localInverse g idV 0
  have hw : w 0 = 0 := by simpa only [hg] using h.localInverse_apply_image
  have hr : ∀ᶠ x in 𝓝 0, g (w x) = x := by simpa only [hg] using h.eventually_right_inverse
  have hd : HasFDerivAt w (ContinuousLinearMap.id L (Fin d → L)) 0 := by
    have hh : HasFDerivAt w (ContinuousLinearMap.id L (Fin d → L)) (g 0) :=
      h.to_localInverse.hasFDerivAt
    rwa [hg] at hh
  have tw : Tendsto w (𝓝 0) (𝓝 0) := by simpa only [hw] using hd.continuousAt.tendsto
  have te : Tendsto exp (𝓝 0) (𝓝 0) := by simpa only [h0] using he.tendsto
  let S := Submodule.span L (Set.range log)
  have mem : ∀ᶠ x in 𝓝 (0 : Fin d → L), (∀ j, x j ∈ Set.range (algebraMap K L)) → w x ∈ S := by
    filter_upwards [hr,tw.eventually hv,(te.comp tw).eventually lift] with x hx hy hz
    intro halg
    have heq : E.ambientCoord C (exp (w x)) = x := hx
    obtain ⟨y,ey⟩ := hz (by simp only [Function.comp_apply,heq]; exact halg)
    exact Submodule.subset_span ⟨y,hy y ey⟩
  have hp := (Fact.out : p.Prime).pos
  have ht : Tendsto (fun n : ℕ => (p : L)^n) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc,
      Eventually.of_forall fun n => pow_ne_zero n (Nat.cast_ne_zero.mpr hp.ne')⟩
  have axis (j : Fin d) : Pi.single j (1 : L) ∈ S := by
    let v : Fin d → L := Pi.single j 1
    have line : HasDerivAt (fun u : L => u • v) v 0 := by
      simpa using (hasDerivAt_id' (0 : L)).smul_const v
    have hw' : HasFDerivAt w (ContinuousLinearMap.id L (Fin d → L)) ((0 : L) • v) := by
      simpa using hd
    have diff : HasDerivAt (w ∘ (fun u : L => u • v)) v 0 := hw'.comp_hasDerivAt 0 line
    apply S.isClosed_of_finiteDimensional.mem_of_tendsto (diff.tendsto_slope.comp ht)
    have lim : Tendsto (fun n : ℕ => (p : L)^n • v) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc).smul
        (tendsto_const_nhds (x := v))
    filter_upwards [lim.eventually mem] with n hmem
    simp only [Function.comp_apply,slope_def_module,zero_smul,hw,sub_zero]
    apply S.smul_mem
    apply hmem
    intro j'
    refine ⟨(p : K)^n * (Pi.single j (1 : K) : Fin d → K) j', ?_⟩
    by_cases hji : j' = j <;> simp [v,Pi.single_apply,hji]
  apply top_unique
  intro z _
  have eq : z = ∑ j, z j • Pi.single j (1 : L) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [eq]
  exact S.sum_mem fun j _ => S.smul_mem _ (axis j)

end Q484.Curve

