import Q484.AddGauss.Series

open Filter Topology
namespace Q484.AddGauss

theorem gauss_eval {L : Type} [NontriviallyNormedField L] [CompleteSpace L]
    [IsUltrametricDist L] {n : ℕ} (b : (Fin n → ℕ) → L) {r B : ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (hb : ∀ m, ‖b m‖ * r ^ (∑ k, m k) ≤ B)
    (z : Fin n → L) (hz : ‖z‖ ≤ r)
    (hs : Summable (fun m => ‖b m * ∏ k, z k ^ m k‖)) :
    ‖∑' m, b m * ∏ k, z k ^ m k‖ ≤ B := by
  classical
  have ht (m : Fin n → ℕ) : ‖b m * ∏ k, z k ^ m k‖ ≤ B :=
    (series_term_bound b hr hb z m).trans
      (mul_le_of_le_one_right hB (pow_le_one₀ (div_nonneg (norm_nonneg _) hr.le)
        ((div_le_one hr).mpr hz)))
  have hlim : Tendsto (fun s : Finset (Fin n → ℕ) => ∑ m ∈ s, b m * ∏ k, z k ^ m k)
      atTop (𝓝 (∑' m, b m * ∏ k, z k ^ m k)) := hs.of_norm.hasSum
  apply le_of_tendsto hlim.norm
  apply Eventually.of_forall
  intro s
  change ‖∑ m ∈ s, b m * ∏ k, z k ^ m k‖ ≤ B
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | @insert m s hm ih =>
    rw [Finset.sum_insert hm]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ht m) ih)

end Q484.AddGauss

