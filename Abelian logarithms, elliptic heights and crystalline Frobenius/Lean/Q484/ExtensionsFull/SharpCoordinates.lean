import Q484.MovingCompare.ChainBasis
import Q484.Stopping.TargetCramer
import Q484.Stopping.TargetMinor
import Q484.Stopping.TargetCoeffScale

namespace Q484.ExtensionsFull
open Q484.MovingCompare Q484.Stopping
open scoped Classical
set_option maxHeartbeats 1800000

variable {ι : Type} [Fintype ι] {w m : ℕ} {W : Submodule ℚ (ι → ℚ)}

/-- The Euclidean distance is attained. Passing to each coordinate introduces
no dimension factor and no slack in the tolerance. -/
theorem sharp_distance_coordinates (v : Module.Basis (Fin w) ℤ (lattice W))
    (x : EuclideanSpace ℂ ι) {ε : ℝ}
    (h : Metric.infDist x (complexSpace W : Set (EuclideanSpace ℂ ι)) ≤ ε) :
    ∃ u : Fin w → ℂ, ∀ g, ‖x g - ∑ j, ((v j).val g : ℂ) * u j‖ ≤ ε := by
  obtain ⟨y,hy,he⟩ := (complexSpace W).closed_of_finiteDimensional.exists_infDist_eq_dist
    ⟨0, (complexSpace W).zero_mem⟩ x
  rw [he, dist_eq_norm] at h
  let b := latticeComplexBasis v
  let z : complexSpace W := ⟨y,hy⟩
  let u := fun j => b.repr z j
  refine ⟨u, fun g => ?_⟩
  have rep := congrArg (complexSpace W).subtype (b.sum_repr z)
  simp only [map_sum, map_smul] at rep
  have hg := congrArg (EuclideanSpace.proj g : EuclideanSpace ℂ ι →L[ℂ] ℂ) rep
  simp only [map_sum, map_smul, b, latticeComplexBasis, Module.Basis.mk_apply] at hg
  change ∑ j, u j * ((v j).val g : ℂ) = y g at hg
  have hs : ∑ j, ((v j).val g : ℂ) * u j = y g :=
    (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans hg
  rw [hs]
  refine le_trans ?_ h
  change ‖(x-y) g‖ ≤ ‖x-y‖
  rw [EuclideanSpace.norm_eq]
  exact (Real.le_sqrt_of_sq_le (Finset.single_le_sum
    (f := fun i => ‖(x-y) i‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ g)))

theorem sharp_bounded_coordinates (v : Module.Basis (Fin w) ℤ (lattice W))
    (A : Matrix ι (Fin w) ℤ) (B : Matrix (Fin w) ι ℤ)
    (hA : ∀ i j, A i j = (v j).val i) (hBA : B * A = 1)
    (hv : ∀ j, ‖(v j).val‖ ≤ (m : ℝ))
    (x : EuclideanSpace ℂ ι) {ε : ℝ}
    (h : Metric.infDist x (complexSpace W : Set (EuclideanSpace ℂ ι)) ≤ ε)
    (hx : ∀ i, ‖x i‖ + ε ≤ (2 : ℝ)^m)
    (hc : (w.factorial : ℝ) * ((2 : ℝ)^m)^w ≤ (2 : ℝ)^(m^2)) :
    ∃ u : Fin w → ℂ, (∀ j, ‖u j‖ ≤ (2 : ℝ)^(m^2)) ∧
      ∀ i, ‖x i - ∑ j, (A i j : ℂ) * u j‖ ≤ ε := by
  obtain ⟨u,hu⟩ := sharp_distance_coordinates v x h
  have he : ∀ i, ‖x i - ∑ j, (A i j : ℂ) * u j‖ ≤ ε := by
    simpa only [hA] using hu
  refine ⟨u,?_,he⟩
  obtain ⟨f,hf⟩ := target_minor A B hBA
  intro j
  refine (target_cramer _ hf u (show 1 ≤ (2:ℝ)^m from one_le_pow₀ (by norm_num))
    ?_ ?_ j).trans hc
  · intro i l
    change ‖(A (f i) l : ℂ)‖ ≤ _
    rw [hA, Complex.norm_intCast]
    have hh := (norm_le_pi_norm (v l).val (f i)).trans (hv l)
    rw [Int.norm_eq_abs] at hh
    exact hh.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le)
  · intro i
    let y := ∑ j, (A (f i) j : ℂ) * u j
    change ‖y‖ ≤ _
    calc
      _ = ‖x (f i) - (x (f i) - y)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans ((add_le_add le_rfl (he (f i))).trans (hx (f i)))

end Q484.ExtensionsFull
