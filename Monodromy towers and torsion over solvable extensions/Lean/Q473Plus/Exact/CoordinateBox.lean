import Mathlib

namespace Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {V I K : Type*} [NormedAddCommGroup V]
    [NormedSpace ℚ_[p] V] [Finite I] [Finite K]

theorem coordinateBox (c : V →ₗ[ℚ_[p]] I → K → ℚ_[p]) (inj : Function.Injective c) :
    ∃ C : Set V, IsCompact C ∧ ∀ x, (∀ i j, ‖c x i j‖ ≤ 1) → x ∈ C := by
  classical
  letI := Fintype.ofFinite I
  letI := Fintype.ofFinite K
  obtain ⟨f,hf⟩ := c.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let S : Set (I → K → ℚ_[p]) := Set.univ.pi fun _ =>
    Set.univ.pi fun _ => Metric.closedBall (0 : ℚ_[p]) 1
  have hc : IsCompact S := isCompact_univ_pi fun _ =>
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine ⟨f '' S,hc.image f.continuous_of_finiteDimensional,fun x h => ⟨c x,?_,?_⟩⟩
  · intro i _ j _
    simpa only [Metric.mem_closedBall,dist_zero_right] using h i j
  · exact LinearMap.congr_fun hf x

theorem activeCoordinates (c : V →ₗ[ℚ_[p]] I → K → ℚ_[p])
    (nonzero : ∀ i, ∃ x j, c x i j ≠ 0) (S : Set V)
    (span : Submodule.span ℚ_[p] S = ⊤) (i : I) :
    ∃ x ∈ S, ∃ j, c x i j ≠ 0 := by
  by_contra! hz
  obtain ⟨x,j,hj⟩ := nonzero i
  apply hj
  clear hj
  have hx : x ∈ Submodule.span ℚ_[p] S := by rw [span]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => exact hz x hx j
  | zero => simp
  | add x y _ _ h k => simp [h,k]
  | smul a x _ h => simp [h]

end Q473Plus.Exact
