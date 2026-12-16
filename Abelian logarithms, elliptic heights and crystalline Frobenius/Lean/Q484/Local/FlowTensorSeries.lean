import Q484.Local.FlowIdentity

namespace Q484.Local
open scoped ENNReal Topology TensorProduct
open FormalMultilinearSeries Finset

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
  {r : ℝ≥0∞}

lemma flow_product_series {f g : K → K} {p q : FormalMultilinearSeries K K K}
    (hf : HasFPowerSeriesOnBall f p 0 r) (hg : HasFPowerSeriesOnBall g q 0 r) :
    ∃ u : FormalMultilinearSeries K K K, HasFPowerSeriesOnBall (f * g) u 0 r := by
  let a := fun n : ℕ => ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, p.coeff ij.1 * q.coeff ij.2
  refine ⟨ofScalars K a, ?_, hf.r_pos, ?_⟩
  · apply ENNReal.le_of_forall_nnreal_lt
    intro t ht
    apply FormalMultilinearSeries.le_radius_of_summable_norm
    have hp := p.summable_norm_mul_pow (ht.trans_le hf.r_le)
    have hq := q.summable_norm_mul_pow (ht.trans_le hg.r_le)
    have h := summable_norm_sum_mul_antidiagonal_of_summable_norm hp.norm hq.norm
    refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ h
    intro n
    rw [ofScalars_norm]
    refine le_trans ?_ (Real.le_norm_self _)
    unfold a
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity : 0 ≤ (t : ℝ)^n)).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro ij hij
    have hp' : ‖p.coeff ij.1‖ ≤ ‖p ij.1‖ := by
      unfold FormalMultilinearSeries.coeff
      simpa only [Pi.one_apply, norm_one, Finset.prod_const_one, mul_one] using
        (p ij.1).le_opNorm (1 : Fin ij.1 → K)
    have hq' : ‖q.coeff ij.2‖ ≤ ‖q ij.2‖ := by
      unfold FormalMultilinearSeries.coeff
      simpa only [Pi.one_apply, norm_one, Finset.prod_const_one, mul_one] using
        (q ij.2).le_opNorm (1 : Fin ij.2 → K)
    rw [norm_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.mp hij, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hp' (by positivity))
      (mul_le_mul_of_nonneg_right hq' (by positivity)) (by positivity) (by positivity)
  · intro z hz
    have hp := p.summable_norm_apply (Metric.eball_subset_eball hf.r_le hz)
    have hq := q.summable_norm_apply (Metric.eball_subset_eball hg.r_le hz)
    have he := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hp hq
    rw [(hf.hasSum hz).tsum_eq, (hg.hasSum hz).tsum_eq] at he
    rw [Pi.mul_apply, he]
    convert (summable_norm_sum_mul_antidiagonal_of_summable_norm hp hq).of_norm.hasSum using 1
    funext n
    rw [ofScalars_apply_eq, smul_eq_mul]
    unfold a
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    rw [apply_eq_pow_smul_coeff, apply_eq_pow_smul_coeff, smul_eq_mul, smul_eq_mul,
      ← Finset.HasAntidiagonal.mem_antidiagonal.mp hij, pow_add]
    ring

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
  (φ : K → R →ₐ[K] K) (ψ : K → S →ₐ[K] K)

noncomputable def flowTensorPoint (z : K) : R ⊗[K] S →ₐ[K] K :=
  Algebra.TensorProduct.lift (φ z) (ψ z) (fun _ _ => Commute.all _ _)

theorem flow_tensor_series
    (hφ : ∀ x, ∃ p : FormalMultilinearSeries K K K, HasFPowerSeriesOnBall (fun z => φ z x) p (0 : K) r)
    (hψ : ∀ y, ∃ q : FormalMultilinearSeries K K K, HasFPowerSeriesOnBall (fun z => ψ z y) q (0 : K) r)
    (t : R ⊗[K] S) :
    ∃ p : FormalMultilinearSeries K K K, HasFPowerSeriesOnBall (fun z => flowTensorPoint φ ψ z t) p (0 : K) r := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    obtain ⟨p, hp⟩ := hφ x
    obtain ⟨q, hq⟩ := hψ y
    simpa only [flowTensorPoint, Algebra.TensorProduct.lift_tmul, Pi.mul_def] using
      flow_product_series hp hq
  | add x y hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p + q, by simpa only [map_add, Pi.add_def] using hp.add hq⟩

theorem flow_tensor_zero
    (hφ : ∀ x, ∃ p : FormalMultilinearSeries K K K, HasFPowerSeriesOnBall (fun z => φ z x) p (0 : K) r)
    (hψ : ∀ y, ∃ q : FormalMultilinearSeries K K K, HasFPowerSeriesOnBall (fun z => ψ z y) q (0 : K) r)
    (t : R ⊗[K] S) (he : ∀ᶠ z in 𝓝 (0 : K), flowTensorPoint φ ψ z t = 0)
    (z : K) (hz : z ∈ Metric.eball (0 : K) r) : flowTensorPoint φ ψ z t = 0 := by
  obtain ⟨p, hp⟩ := flow_tensor_series φ ψ hφ hψ t
  obtain ⟨q, hq⟩ := hφ 0
  have h0 : HasFPowerSeriesOnBall (fun _ : K => (0 : K)) q 0 r := by simpa using hq
  exact (flow_identity hp h0 he).2 hz

end Q484.Local


