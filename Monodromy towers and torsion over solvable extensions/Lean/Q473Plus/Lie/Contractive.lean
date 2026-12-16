import Q473Plus.Lie.TripleSystem

namespace Q473Plus.Lie.Grid

variable {K R : Type} [NormedField K] [IsUltrametricDist K] [CommRing R] {n : ℕ}

private theorem sum_bound (v : Fin n → K) {c : ℝ} (hc : 0 ≤ c)
    (hv : ∀ j, ‖v j‖ ≤ c) : ‖∑ j, v j‖ ≤ c := by
  suffices ∀ S : Finset (Fin n), ‖∑ j ∈ S, v j‖ ≤ c from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using hc
  | @insert j S hj ih =>
    rw [Finset.sum_insert hj]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hv j) ih)

theorem bracket_bound (i : R →+* K) (ball : ∀ a, ‖i a‖ ≤ 1)
    (b : Fin n → Fin n → Fin n → R)
    (B : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K))
    (hb : ∀ v w k, B v w k = ∑ j, ∑ l, i (b k j l) * v j * w l)
    (x y : Fin n → K) : ‖B x y‖ ≤ ‖x‖ * ‖y‖ := by
  have h := mul_nonneg (norm_nonneg x) (norm_nonneg y)
  apply (pi_norm_le_iff_of_nonneg h).mpr
  intro k
  rw [hb]
  refine sum_bound _ h fun j => sum_bound _ h fun l => ?_
  rw [norm_mul, norm_mul]
  refine mul_le_mul ?_ (norm_le_pi_norm y l) (norm_nonneg _) (norm_nonneg _)
  exact (mul_le_of_le_one_left (norm_nonneg _) (ball _)).trans (norm_le_pi_norm x j)

theorem detector_bound (i : R →+* K) (ball : ∀ a, ‖i a‖ ≤ 1)
    (f : Fin n → R) (φ : (Fin n → K) →ₗ[K] K)
    (hf : ∀ z, φ z = ∑ j, i (f j) * z j)
    (z : Fin n → K) : ‖φ z‖ ≤ ‖z‖ := by
  rw [hf]
  refine sum_bound _ (norm_nonneg z) fun j => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ball _)).trans (norm_le_pi_norm z j)

theorem residual_continuous (i : R →+* K) (b : Fin n → Fin n → Fin n → R)
    (B : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K))
    (hb : ∀ v w k, B v w k = ∑ j, ∑ l, i (b k j l) * v j * w l) :
    Continuous (Triple.residual B) := by
  have pair {T : Type} [TopologicalSpace T] (v w : T → Fin n → K)
      (hv : Continuous v) (hw : Continuous w) : Continuous (fun t => B (v t) (w t)) := by
    apply continuous_pi
    intro k
    simp only [hb]
    fun_prop
  unfold Triple.residual Triple.quad
  apply Continuous.sub
  · refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_) <;>
      apply pair <;> fun_prop
  · fun_prop

end Q473Plus.Lie.Grid
