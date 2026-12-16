import Q484.Signed.CMSigmaLog

namespace Q484.Signed
open Filter Topology Q484.Height

variable {I F L : Type*} {ι G : I → Type*} [∀ i, AddCommGroup (G i)]
    [NontriviallyNormedField L] [CharZero L]

/-- All sufficiently large powers work simultaneously, including for repeated indices. -/
theorem cm_residual_disc [Finite I] [∀ i, Finite (ι i)]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (v : ∀ i, ι i → G i) (q : ∀ i, G i → L) (P : ∀ i, G i → L → Prop)
    (small : ∀ i j k w, w = v i j ∨ w = v i k ∨ w = v i j + v i k →
      q i w ≠ 0 ∧ ∀ᶠ z in 𝓝 (0 : L), z ≠ 0 → P i w z) :
    ∀ᶠ r : ℕ in atTop, ∀ i j k w, w = v i j ∨ w = v i k ∨ w = v i j + v i k →
      P i w ((p : L)^r * q i w) := by
  have hn : ‖(p : L)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] L) p, norm_algebraMap']
    exact Padic.norm_p_lt_one
  have hp : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
  have h (w : G i) (hw : w = v i j ∨ w = v i k ∨ w = v i j + v i k) :
      ∀ᶠ r : ℕ in atTop, P i w ((p : L)^r * q i w) := by
    obtain ⟨hq,hs⟩ := small i j k w hw
    have ht : Tendsto (fun r : ℕ => (p : L)^r * q i w) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn).mul_const (q i w)
    filter_upwards [ht.eventually hs] with r hr
    exact hr (mul_ne_zero (pow_ne_zero _ hp) hq)
  filter_upwards [h _ (.inl rfl), h _ (.inr (.inl rfl)), h _ (.inr (.inr rfl))] with r hj hk hjk
  rintro w (rfl | rfl | rfl)
  · exact hj
  · exact hk
  · exact hjk

/-- The common multiplier cancels from the correction term after normalizing
both polarizations by its square. -/
theorem cm_normalized_grid_entries [Field F] [Algebra F L]
    (log : L → L) (hm : ∀ a b : L, a ≠ 0 → b ≠ 0 → log (a * b) = log a + log b)
    (D S R d s e q : ∀ i, G i → L) (l μ : I → F) (n : I → ℕ)
    (v : ∀ i, ι i → G i) (H : ∀ i, Sym2 (ι i) → L)
    (J : Sym2 (Σ i, ι i) → L) (m : L) (hm0 : m ≠ 0)
    (hH : ∀ i j k, H i s(j,k) =
      heightPolar (fun w => 2 * log (d i w / s i w)) (v i j) (v i k) / m^2)
    (hJ : ∀ i j k, J s(⟨i,j⟩,⟨i,k⟩) =
      heightPolar (fun w => 2 * log (D i w / S i w)) (v i j) (v i k) / m^2)
    (hq : ∀ i j k, q i (v i j + v i k) = q i (v i j) + q i (v i k))
    (data : ∀ i j k w, w = v i j ∨ w = v i k ∨ w = v i j + v i k →
      D i w ≠ 0 ∧ S i w ≠ 0 ∧ R i w ≠ 0 ∧ d i w ≠ 0 ∧ s i w ≠ 0 ∧ e i w ≠ 0 ∧
      D i w ^ 2 = R i w * d i w ^ (2 * n i) ∧
      S i w ^ 2 = R i w * s i w ^ (2 * n i) * e i w ∧
      log (e i w) = -algebraMap F L (l i) * algebraMap F L (μ i) * (m * q i w) ^ 2) :
    ∀ i j k, J s(⟨i,j⟩,⟨i,k⟩) = algebraMap F L (n i : F) * H i s(j,k) +
      algebraMap F L (l i) * algebraMap F L (μ i) * (q i (v i j) * q i (v i k)) := by
  intro i j k
  have ht := cm_sigma_polar log hm (D i) (S i) (R i) (d i) (s i) (e i)
    (fun w => m * q i w) (algebraMap F L (l i)) (algebraMap F L (μ i)) (n i)
    (v i j) (v i k) (by rw [hq, mul_add]) (data i j k)
  rw [hJ, hH, map_natCast, ht]
  field_simp
  <;> ring

end Q484.Signed
