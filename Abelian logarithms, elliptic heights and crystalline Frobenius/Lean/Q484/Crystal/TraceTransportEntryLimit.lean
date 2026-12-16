import Q484.Crystal.TraceTransportPower

namespace Q484.Crystal
open Filter Topology
set_option maxHeartbeats 2800000

theorem trace_transport_entry_limit {K : Type*} [NormedField K] [IsUltrametricDist K]
    (D B R : Matrix (Fin 2) (Fin 2) K)
    (P E : ℕ → Matrix (Fin 2) (Fin 2) K) (q : ℕ)
    (hd : ∀ n : ℕ, ∀ i j, ‖(D^n) i j‖ ≤ (q : ℝ)^n)
    (hb : ∀ n : ℕ, ∀ i j, ‖(B^n) i j‖ ≤ 1)
    (s t : ℕ → ℝ)
    (he : ∀ᶠ n in atTop, ∀ i j, ‖E n i j‖ ≤ s n)
    (hp : ∀ᶠ n in atTop, ∀ i j, ‖P n i j‖ ≤ t n)
    (hs : Tendsto (fun n : ℕ => (q : ℝ)^n * s n) atTop (𝓝 0))
    (ht : Tendsto (fun n : ℕ => (q : ℝ)^n * t n) atTop (𝓝 0))
    (i j : Fin 2) :
    Tendsto (fun n : ℕ => (D^n * E n + D^n * P n * B^n * R) i j) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := (Set.finite_range
    (fun ij : Fin 2 × Fin 2 => ‖R ij.1 ij.2‖)).bddAbove
  have bound (u v : Fin 2) : ‖R u v‖ ≤ C := hC ⟨(u,v),rfl⟩
  have hc : 0 ≤ C := (norm_nonneg _).trans (bound 0 0)
  have first : Tendsto (fun n : ℕ => (D^n * E n) i j) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hs
    filter_upwards [he] with n hn
    exact trace_transport_matrix_mul_bound _ _ _ _ (by positivity)
      ((norm_nonneg _).trans (hn 0 0)) (hd n) hn i j
  have second : Tendsto (fun n : ℕ => (D^n * P n * B^n * R) i j) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hlim := (ht.mul_const (1 : ℝ)).mul_const C
    rw [zero_mul,zero_mul] at hlim
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
    filter_upwards [hp] with n hn
    have hn0 : 0 ≤ t n := (norm_nonneg _).trans (hn 0 0)
    have a := trace_transport_matrix_mul_bound _ _ _ _ (pow_nonneg (Nat.cast_nonneg q) n)
      hn0 (hd n) hn
    have b := trace_transport_matrix_mul_bound _ _ _ _ (by positivity) zero_le_one a (hb n)
    exact trace_transport_matrix_mul_bound _ _ _ _ (by positivity) hc b bound i j
  simpa only [Matrix.add_apply,add_zero] using first.add second

end Q484.Crystal
