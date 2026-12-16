import Q484.QuantFull.SideBudget
import Q484.Quant.FunctionalHeight
import Q484.Stopping.Complexify

namespace Q484.QuantTheta
open Q484.MovingCompare Q484.Stopping Q484.Main Q484.Readout
open scoped Classical

variable {J κ : Type} [Fintype J] [Fintype κ]

theorem permuteMember (e : J ≃ κ) (F : Set (κ → ℤ)) {z : κ → ℂ}
    (hz : z ∈ equationSpace ℂ F) :
    WithLp.toLp 2 (z ∘ e) ∈ complexSpace (pull e (equationSpace ℚ F)) := by
  rw [equationSpace_complexify] at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    have hm : w ∘ e ∈ pull e (equationSpace ℚ F) := by
      change (w ∘ e) ∘ e.symm ∈ equationSpace ℚ F
      rw [show (w ∘ e) ∘ e.symm = w by funext i; simp]
      exact hw
    exact Submodule.subset_span ⟨⟨w ∘ e, hm⟩, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ a hx

theorem permuteDist (e : J ≃ κ) (F : Set (κ → ℤ)) {x : κ → ℂ} {ε : ℝ}
    (hx : Metric.infDist x (equationSpace ℂ F : Set _) ≤ ε) :
    Metric.infDist (WithLp.toLp 2 (x ∘ e) : EuclideanSpace ℂ J)
      (complexSpace (pull e (equationSpace ℚ F)) : Set _) ≤
        Real.sqrt (Fintype.card J : ℝ) * ε := by
  letI := FiniteDimensional.proper ℂ (κ → ℂ)
  obtain ⟨v,hv,he⟩ := (equationSpace ℂ F).closed_of_finiteDimensional.exists_infDist_eq_dist
    ⟨0,(equationSpace ℂ F).zero_mem⟩ x
  rw [he, dist_eq_norm] at hx
  refine (Metric.infDist_le_dist_of_mem (permuteMember e F hv)).trans ?_
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _))
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  change ∑ i : J, ‖(x-v) (e i)‖ ^ 2 ≤ _
  calc
    _ ≤ ∑ _i : J, ‖x-v‖ ^ 2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (x-v) (e i)) _
    _ = _ := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; simp

theorem permuteCutDist (e : J ≃ κ) (F : Set (κ → ℤ)) (c : κ → ℤ)
    {x : κ → ℂ} {ε : ℝ}
    (hx : Metric.infDist x
      (↑(equationSpace ℂ F ⊓ LinearMap.ker (integralForm ℂ c)) : Set _) ≤ ε) :
    Metric.infDist (WithLp.toLp 2 (x ∘ e) : EuclideanSpace ℂ J)
      (complexSpace (pull e (equationSpace ℚ F ⊓ LinearMap.ker (integralForm ℚ c))) : Set _) ≤
        Real.sqrt (Fintype.card J : ℝ) * ε := by
  have hQ : equationSpace ℚ F ⊓ LinearMap.ker (integralForm ℚ c) =
      equationSpace ℚ (insert c F) := by
    ext y
    simp only [Submodule.mem_inf, LinearMap.mem_ker, equationSpace_iff, Set.forall_mem_insert]
    exact and_comm
  have hC : equationSpace ℂ F ⊓ LinearMap.ker (integralForm ℂ c) =
      equationSpace ℂ (insert c F) := by
    ext y
    simp only [Submodule.mem_inf, LinearMap.mem_ker, equationSpace_iff, Set.forall_mem_insert]
    exact and_comm
  rw [hC] at hx
  rw [hQ]
  exact permuteDist e (insert c F) hx

#print axioms permuteDist
#print axioms permuteCutDist
end Q484.QuantTheta

