import Q484.Tensor.EnvelopeCost
import Q484.Tensor.EnvelopeVal

namespace Q484.Local
open NumberField IsDedekindDomain Q484.Smooth Q484.Tensor

variable {K : Type*} [Field K] [NumberField K]

private theorem finite_envelope_support (n : HeightOneSpectrum (𝓞 K) → ℕ)
    (f : FinitePlace K → ℝ) (a : InfinitePlace K → ℝ) {H : ℝ}
    (ha : ∀ w, 0 ≤ a w) (hc : ∀ s, coefficientCost s f a ≤ H)
    (hn : ∀ p, (n p : ℝ) * Real.log (Ideal.absNorm p.asIdeal : ℝ) ≤ f (FinitePlace.mk p)) :
    (Function.support n).Finite := by
  classical
  have hv : Function.Injective (FinitePlace.mk (K := K)) :=
    (FinitePlace.equivHeightOneSpectrum (K := K)).symm.injective
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt (H * (Module.finrank ℚ K : ℝ) / Real.log 2)
  by_contra hi
  have hinf : (Function.support n).Infinite := hi
  obtain ⟨s, hs, hcard⟩ := hinf.exists_subset_card_eq m
  apply (not_le_of_gt ((div_lt_iff₀ hlog).mp hm))
  refine le_trans ?_ (envelope_sum_le s FinitePlace.mk hv f a ha hc)
  rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun p hp => ?_
  have hp0 : n p ≠ 0 := hs hp
  have hp1 : (1 : ℝ) ≤ n p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp0
  have hp2 : (2 : ℝ) ≤ Ideal.absNorm p.asIdeal := by
    exact_mod_cast (show 2 ≤ Ideal.absNorm p.asIdeal from HeightOneSpectrum.one_lt_absNorm p)
  exact (le_mul_of_one_le_left hlog.le hp1).trans
    ((mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hp2)
      (Nat.cast_nonneg _)).trans (hn p))

theorem jointEnvelope.ideal {family : K → Prop} {H : ℝ} (h : jointEnvelope family H) :
    ∃ D : Ideal (𝓞 K), D ≠ ⊥ ∧ normalizedLogNorm D ≤ H ∧
      ∀ x, family x → IdealClears D x := by
  classical
  obtain ⟨f, a, hf, ha, hx, _, hc⟩ := h
  let n := fun p : HeightOneSpectrum (𝓞 K) =>
    ⌊f (FinitePlace.mk p) / Real.log (Ideal.absNorm p.asIdeal : ℝ)⌋₊
  have hn : ∀ p, (n p : ℝ) * Real.log (Ideal.absNorm p.asIdeal : ℝ) ≤ f (FinitePlace.mk p) :=
    fun p => envelopeVal_cost p f hf
  have hs := finite_envelope_support n f a ha hc hn
  let S := hs.toFinset
  refine ⟨∏ p ∈ S, p.asIdeal ^ n p, ?_, envelope_cost S n FinitePlace.mk
    (FinitePlace.equivHeightOneSpectrum (K := K)).symm.injective f a ha hc (fun p _ => hn p), ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ p.ne_bot
  intro x hfx r hr
  have hm (p : HeightOneSpectrum (𝓞 K)) : r ∈ p.asIdeal ^ n p := by
    by_cases hp : p ∈ S
    · have hle : (∏ q ∈ S, q.asIdeal ^ n q) ≤ p.asIdeal ^ n p := by
        rw [← Finset.mul_prod_erase S (fun q => q.asIdeal ^ n q) hp]
        exact Ideal.mul_le_left
      exact hle hr
    · have hz : n p = 0 := by
        by_contra hne
        exact hp (hs.mem_toFinset.mpr hne)
      simp [hz]
  have hint : algebraMap (𝓞 K) K r * x ∈ (algebraMap (𝓞 K) K).range := by
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro p
    rw [map_mul, p.valuation_of_algebraMap]
    refine (mul_le_mul' ((p.intValuation_le_pow_iff_mem r (n p)).mpr (hm p))
      (show p.valuation K x ≤ WithZero.exp (n p : ℤ) from
        envelopeVal_le p x f (fun v => hx v x hfx))).trans ?_
    rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
  obtain ⟨b, hb⟩ := hint
  exact ⟨b, hb.symm⟩

end Q484.Local
