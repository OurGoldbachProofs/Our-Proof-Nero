import Q484.Readout.SeriesUnique
import Q484.Local.DiscIndices

namespace Q484.Readout
open Filter Topology Q484.Local

variable {l n : ℕ}
    (P : (Fin l → ℕ) → (Fin n → ℕ) → ℂ)
    (R : (Fin l → ℂ) → (Fin n → ℕ) → ℂ)
    (f : (Fin l → ℂ) → (Fin n → ℂ) → ℂ)
    (hp : ∀ᶠ ξ in 𝓝 (0 : Fin l → ℂ), ∀ᶠ w in 𝓝 (0 : Fin n → ℂ),
      HasSum (fun p : (Fin l → ℕ) × (Fin n → ℕ) =>
        P p.1 p.2 * (∏ i, ξ i ^ p.1 i) * ∏ u, w u ^ p.2 u) (f ξ w))
    (hr : ∀ᶠ ξ in 𝓝 (0 : Fin l → ℂ), ∀ᶠ w in 𝓝 (0 : Fin n → ℂ),
      HasSum (fun a => R ξ a * ∏ u, w u ^ a u) (f ξ w))

include hp hr

theorem nodeExtract :
    ∀ᶠ ξ in 𝓝 (0 : Fin l → ℂ), ∀ a,
      HasSum (fun j => P j a * ∏ i, ξ i ^ j i) (R ξ a) := by
  filter_upwards [hp,hr] with ξ hξ hR
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hξ.and hR)
  obtain ⟨r,hr₀,hrε⟩ := exists_between hε
  have hconst : (fun _ : Fin n => (r : ℂ)) ∈ Metric.ball (0 : Fin n → ℂ) ε := by
    rw [Metric.mem_ball, dist_zero_right]
    apply lt_of_le_of_lt _ hrε
    apply (pi_norm_le_iff_of_nonneg hr₀.le).mpr
    intro i
    simp [abs_of_pos hr₀]
  let c := fun a : Fin n → ℕ => ∑' j, P j a * ∏ i, ξ i ^ j i
  have hc (a : Fin n → ℕ) : HasSum (fun j => P j a * ∏ i, ξ i ^ j i) (c a) := by
    have h := (hball hconst).1.summable.comp_injective
      (show Function.Injective (fun j : Fin l → ℕ => (j,a)) from
        fun _ _ he => congrArg Prod.fst he)
    have hn : (∏ u, (r : ℂ) ^ a u) ≠ 0 := by
      exact Finset.prod_ne_zero_iff.mpr fun u _ => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr₀.ne')
    apply Summable.hasSum
    simpa only [Function.comp_def, mul_inv_cancel_right₀ hn] using
      h.mul_right (∏ u, (r : ℂ) ^ a u)⁻¹
  have hall (v : Fin n → ℂ) (hv : ∀ i, ‖v i‖ = 1) :
      (fun i => (r : ℂ) * v i) ∈ Metric.ball (0 : Fin n → ℂ) ε := by
    rw [Metric.mem_ball, dist_zero_right]
    apply lt_of_le_of_lt _ hrε
    apply (pi_norm_le_iff_of_nonneg hr₀.le).mpr
    intro i
    simp [hv, abs_of_pos hr₀]
  have he := series_unique hr₀ c (R ξ) (fun v => f ξ (fun i => (r : ℂ) * v i))
    (fun v hv => by
      have hs : HasSum (fun p : (Fin n → ℕ) × (Fin l → ℕ) =>
          P p.2 p.1 * (∏ i, ξ i ^ p.2 i) * ∏ u, ((r : ℂ) * v u) ^ p.1 u)
          (f ξ (fun i => (r : ℂ) * v i)) :=
        (Equiv.prodComm _ _).hasSum_iff.mpr (hball (hall v hv)).1
      apply hs.prod_fiberwise
      intro a
      simpa only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc]
        using (hc a).mul_right (∏ u, ((r : ℂ) * v u) ^ a u))
    (fun v hv => by
      simpa only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc]
        using (hball (hall v hv)).2)
  intro a
  rw [← he a]
  exact hc a

theorem nodeExtract_disc (A : ℕ) :
    ∀ᶠ ξ in 𝓝 (0 : Fin l → ℂ), ∀ v : Fin n → ℂ,
      HasSum (fun j => (∑ a ∈ discIndices n A, P j a * ∏ u, v u ^ a u) * ∏ i, ξ i ^ j i)
        (∑ a ∈ discIndices n A, R ξ a * ∏ u, v u ^ a u) := by
  filter_upwards [nodeExtract P R f hp hr] with ξ h
  intro v
  refine (hasSum_sum (s := discIndices n A)
    (fun a _ => (h a).mul_right (∏ u, v u ^ a u))).congr_fun ?_
  intro j
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

end Q484.Readout


