import Q484.AddGauss.Operator
import Q484.AddGauss.Series

open Q484.Local
namespace Q484.AddGauss
noncomputable section

variable {K R G σ : Type} [NontriviallyNormedField K] [CompleteSpace K]
  [CommRing R] [Algebra K R] [AddCommGroup G]
  {X : σ → R} {w : σ → ℝ} {δ : ℝ}

set_option maxHeartbeats 1000000 in
theorem multi (hδ : 0 < δ) (S : G → Prop) (ev : G → R → K)
    (bound : ∀ y, S y → ∀ f s, ChartBound (K := K) X w f s → ‖ev y f‖ ≤ s)
    {d : ℕ} (a : Fin d → K → G) (D : Fin d → ℕ → R → R)
    (op : ∀ i n f s, ChartBound (K := K) X w f s →
      ChartBound (K := K) X w (D i n f) (s * (δ⁻¹)^n))
    (axis : ∀ i y, S y → ∀ z : K, ‖z‖ < δ →
      S (y + a i z) ∧ ∀ f, ev (y + a i z) f = ∑' n, ev y (D i n f) * z ^ n)
    (y : G) (hy : S y) (f : R) (s : ℝ) (hf : ChartBound (K := K) X w f s) :
    ∃ b : (Fin d → ℕ) → K, (∀ n, ‖b n‖ * δ ^ (∑ i, n i) ≤ s) ∧
      ∀ z : Fin d → K, ‖z‖ < δ → S (y + ∑ i, a i (z i)) ∧
        ev (y + ∑ i, a i (z i)) f = ∑' n, b n * ∏ i, z i ^ n i := by
  induction d generalizing f s with
  | zero =>
    refine ⟨fun _ => ev y f, fun n => ?_, fun z _ => ?_⟩
    · simpa using bound y hy f s hf
    · simp [hy]
  | succ d ih =>
    choose b hb eb using fun k : ℕ =>
      ih (fun i => a i.succ) (fun i => D i.succ)
        (fun i => op i.succ) (fun i => axis i.succ)
        (D 0 k f) _ (op 0 k f s hf)
    let c := fun n : Fin (d+1) → ℕ => b (n 0) (fun i => n i.succ)
    have hc (n : Fin (d+1) → ℕ) : ‖c n‖ * δ ^ (∑ i, n i) ≤ s := by
      rw [Fin.sum_univ_succ, add_comm, pow_add, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (hb (n 0) (fun i => n i.succ))
        (pow_nonneg hδ.le (n 0))).trans_eq (by rw [mul_assoc, inv_pow, inv_mul_cancel₀
          (pow_ne_zero _ hδ.ne'), mul_one])
    refine ⟨c, hc, fun z hz => ?_⟩
    let t : Fin d → K := fun i => z i.succ
    have ht : ‖t‖ < δ := (pi_norm_lt_iff hδ).mpr fun i =>
      (norm_le_pi_norm z i.succ).trans_lt hz
    have he := axis 0 _ (eb 0 t ht).1 (z 0) ((norm_le_pi_norm z 0).trans_lt hz)
    rw [Fin.sum_univ_succ, add_comm (a 0 _), ← add_assoc]
    refine ⟨he.1, (he.2 f).trans ?_⟩
    rw [tsum_fin_cons _ (summable_norm_series c hδ hc z hz).of_norm]
    apply tsum_congr
    intro k
    rw [(eb k t ht).2, ← tsum_mul_right]
    apply tsum_congr
    intro n
    rw [Fin.prod_univ_succ]
    simp [c, t, mul_assoc, mul_left_comm, mul_comm]

end
end Q484.AddGauss
