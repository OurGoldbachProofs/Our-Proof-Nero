import Mathlib

namespace Q484.Curve
open Topology

theorem smallLattice {n : ℕ} {U : Set (Fin n → ℚ_[2])} (hU : U ∈ 𝓝 0) :
    ∃ H : OpenAddSubgroup (Fin n → ℚ_[2]), (H : Set (Fin n → ℚ_[2])) ⊆ U ∧
      Nonempty ((Fin n → ℤ_[2]) ≃+ H) := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (Padic.norm_p_lt_one (p := 2))
  let c : ℚ_[2] := (↑(2 : ℕ) : ℚ_[2]) ^ k
  have hc : c ≠ 0 := by simp [c]
  have hsmall : ‖c‖ < ε := by simpa only [c, norm_pow] using hk
  let f : (Fin n → ℤ_[2]) →+ (Fin n → ℚ_[2]) :=
    { toFun := fun x i => c * (x i : ℚ_[2])
      map_zero' := by ext i; simp
      map_add' := by intro x y; ext i; simp [mul_add] }
  have hinj : Function.Injective f := by
    intro x y h
    funext i
    apply Subtype.ext
    exact mul_left_cancel₀ hc (congrFun h i)
  have ho : IsOpen (f.range : Set (Fin n → ℚ_[2])) := by
    apply f.range.isOpen_of_mem_nhds (g := 0)
    refine Metric.mem_nhds_iff.mpr ⟨‖c‖, norm_pos_iff.mpr hc, ?_⟩
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hle := (pi_norm_le_iff_of_nonneg (norm_nonneg c)).mp hx.le
    refine ⟨fun i => ⟨x i / c, ?_⟩, ?_⟩
    · change ‖x i / c‖ ≤ 1
      rw [norm_div, div_le_one (norm_pos_iff.mpr hc)]
      exact hle i
    · funext i
      change c * (x i / c) = x i
      exact mul_div_cancel₀ _ hc
  refine ⟨⟨f.range, ho⟩, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    apply hsub
    rw [Metric.mem_ball, dist_zero_right]
    apply lt_of_le_of_lt _ hsmall
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg c)).mpr
    intro i
    change ‖c * (x i : ℚ_[2])‖ ≤ ‖c‖
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg c) (x i).property
  · exact ⟨AddEquiv.ofBijective f.rangeRestrict
      ⟨fun _ _ h => hinj (congrArg Subtype.val h), fun y => by
        obtain ⟨x, hx⟩ := y.property
        exact ⟨x, Subtype.ext hx⟩⟩⟩

end Q484.Curve
