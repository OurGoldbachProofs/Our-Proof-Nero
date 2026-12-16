import Q484.Arch.Polydisc
import Q484.Arch.JetOperator

namespace Q484.Arch

open Filter

theorem polycircle_series_coeff_le {σ : Type*} [Fintype σ]
    (c : (σ → ℕ) → ℂ) (k : σ → ℕ) (f : (σ → ℂ) → ℂ)
    (hc : Summable (fun j => ‖c j‖))
    (hs : ∀ z : σ → ℂ, (∀ i, ‖z i‖ = 1) →
      HasSum (fun j => c j * ∏ i, z i ^ j i) (f z))
    {B : ℝ} (hb : ∀ z : σ → ℂ, (∀ i, ‖z i‖ = 1) → ‖f z‖ ≤ B) :
    ‖c k‖ ≤ B := by
  classical
  let total := ∑' j, ‖c j‖
  have htotal : Tendsto (fun s : Finset (σ → ℕ) => ∑ j ∈ s, ‖c j‖)
      atTop (nhds total) := hc.hasSum
  have ht : Tendsto (fun s : Finset (σ → ℕ) => B + (total - ∑ j ∈ s, ‖c j‖))
      atTop (nhds B) := by
    simpa only [sub_self, add_zero] using
      (tendsto_const_nhds (x := B)).add ((tendsto_const_nhds (x := total)).sub htotal)
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop ({k} : Finset (σ → ℕ))] with s hsk
  apply polycircle_sum_coeff_le s c k (hsk (Finset.mem_singleton_self k))
  intro z hz
  let g := fun j : σ → ℕ => c j * ∏ i, z i ^ j i
  have he : ‖f z - ∑ j ∈ s, g j‖ ≤ total - ∑ j ∈ s, ‖c j‖ := by
    have hf : Tendsto (fun t : Finset (σ → ℕ) => ∑ j ∈ t, g j) atTop (nhds (f z)) :=
      hs z hz
    refine le_of_tendsto_of_tendsto
      (hf.sub (tendsto_const_nhds (x := ∑ j ∈ s, g j))).norm
      (htotal.sub (tendsto_const_nhds (x := ∑ j ∈ s, ‖c j‖))) ?_
    filter_upwards [eventually_ge_atTop s] with t ht'
    rw [← Finset.sum_sdiff_eq_sub ht', ← Finset.sum_sdiff_eq_sub ht']
    refine (norm_sum_le _ _).trans ?_
    simp [g, norm_prod, hz]
  rw [norm_sub_rev] at he
  exact (norm_le_norm_sub_add _ (f z)).trans
    ((add_le_add he (hb z hz)).trans (add_comm _ _).le)

theorem jet_series_error {d : ℕ} (S : Finset (Fin d → ℕ))
    (a b : (Fin d → ℕ) → ℂ) (f : (Fin d → ℂ) → ℂ)
    (J : ℕ) (hj : ∀ k ∈ S, (∑ i, k i) ≤ J)
    (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) {B : ℝ} (hB : 0 ≤ B)
    (hc : Summable (fun j => ‖(a j - b j) * (r : ℂ) ^ (∑ i, j i)‖))
    (hs : ∀ z : Fin d → ℂ, (∀ i, ‖z i‖ = 1) →
      HasSum (fun j => (a j - b j) * (r : ℂ) ^ (∑ i, j i) *
        ∏ i, z i ^ j i) (f z))
    (hb : ∀ z : Fin d → ℂ, (∀ i, ‖z i‖ = 1) → ‖f z‖ ≤ B) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S a) -
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S b)‖ ≤
      S.card * (B / r ^ J) := by
  apply jetMul_opNorm_error S a b (by positivity)
  intro k hk j hjk
  have he := polycircle_series_coeff_le
    (fun i => (a i - b i) * (r : ℂ) ^ (∑ l, i l)) j f hc hs hb
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le] at he
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr'
    ((Finset.sum_le_sum (fun i _ => hjk i)).trans (hj k hk))) (norm_nonneg _)).trans he

end Q484.Arch
