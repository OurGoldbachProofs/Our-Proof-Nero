import Q484.Local.CoefficientHeight
import Q484.Division.IdealCost

namespace Q484.AddChange
open NumberField IsDedekindDomain Q484.Local Q484.Smooth Q484.Division
variable {L : Type*} [Field L] [NumberField L]

private theorem norm_bound {J D : Ideal (𝓞 L)} (hJ : J ≠ ⊥) (h : J ≤ D) :
    Ideal.absNorm D ≤ Ideal.absNorm J :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hJ))
    (map_dvd Ideal.absNorm (Ideal.dvd_iff_le.mpr h))

private theorem prime_order (J : Ideal (𝓞 L)) (hJ : J ≠ ⊥)
    (p : HeightOneSpectrum (𝓞 L)) :
    ∃ n : ℕ, J ≤ p.asIdeal ^ n ∧ ¬ J ≤ p.asIdeal ^ (n+1) := by
  classical
  have he : ∃ n : ℕ, ¬ J ≤ p.asIdeal ^ (n+1) := by
    refine ⟨Ideal.absNorm J, fun h => ?_⟩
    have hm := norm_bound hJ h
    rw [map_pow] at hm
    exact (not_lt_of_ge hm) ((Nat.lt_succ_self _).trans
      ((Nat.lt_two_pow_self).trans_le
        (Nat.pow_le_pow_left (HeightOneSpectrum.one_lt_absNorm p) _)))
  refine ⟨Nat.find he, ?_, Nat.find_spec he⟩
  cases hh : Nat.find he with
  | zero => simp
  | succ n =>
    by_contra hn
    have := Nat.find_min' he hn
    omega

private theorem prime_bound (J : Ideal (𝓞 L)) (p : HeightOneSpectrum (𝓞 L))
    (n : ℕ) (hn : ¬ J ≤ p.asIdeal ^ (n+1)) (z : L) (hz : IdealClears J z) :
    FinitePlace.mk p z ≤ Real.exp ((n : ℝ) * Real.log (Ideal.absNorm p.asIdeal : ℝ)) := by
  by_cases hzero : z = 0
  · rw [hzero, map_zero]
    exact (Real.exp_pos _).le
  have hv := (p.valuation L).ne_zero_iff.mpr hzero
  have hb : WithZero.log (p.valuation L z) ≤ (n : ℤ) := by
    by_contra! h
    apply hn
    intro r hr
    obtain ⟨b, hb⟩ := hz r hr
    have hm := congrArg (p.valuation L) hb
    rw [map_mul, p.valuation_of_algebraMap, p.valuation_of_algebraMap] at hm
    apply (p.intValuation_le_pow_iff_mem r (n+1)).mp
    apply (mul_le_mul_iff_left₀ (show 0 < p.valuation L z from zero_lt_iff.mpr hv)).mp
    rw [hm]
    refine (p.intValuation_le_one b).trans ?_
    conv_rhs => rhs; rw [← WithZero.exp_log hv]
    rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ hv]
  push_cast
  have hp : 1 < (Ideal.absNorm p.asIdeal : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm p
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_zpow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (Real.log_nonneg hp.le)

theorem ideal_joint_envelope (J : Ideal (𝓞 L)) (hJ : J ≠ ⊥)
    (family : L → Prop) (hclear : ∀ z, family z → IdealClears J z)
    (a : InfinitePlace L → ℝ) (ha : ∀ v, 0 ≤ a v)
    (harch : ∀ v : InfinitePlace L, ∀ z, family z → ‖v.embedding z‖ ≤ Real.exp (a v)) :
    jointEnvelope family (normalizedLogNorm J + coefficientCost ∅ (fun _ => 0) a) := by
  classical
  choose n hle hn using prime_order J hJ
  let cost := fun p : HeightOneSpectrum (𝓞 L) =>
    (n p : ℝ) * Real.log (Ideal.absNorm p.asIdeal : ℝ)
  refine ⟨fun v => cost v.maximalIdeal, a, ?_, ha, ?_, harch, ?_⟩
  · intro v
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
      exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le))
  · intro v z hz
    have h := prime_bound J v.maximalIdeal _ (hn _) z (hclear z hz)
    rw [FinitePlace.mk_maximalIdeal] at h
    exact h
  · intro s
    let t := s.image (fun v => v.maximalIdeal)
    have hd : J ≤ ∏ p ∈ t, p.asIdeal ^ n p :=
      fun r hr => mem_prod_prime_powers t n r (fun p _ => hle p hr)
    have hpos : ∀ p ∈ t, (Ideal.absNorm (p.asIdeal ^ n p) : ℝ) ≠ 0 :=
      fun p _ => Nat.cast_ne_zero.mpr
        (Ideal.absNorm_eq_zero_iff.not.mpr (pow_ne_zero _ p.ne_bot))
    have hs : 0 < (Ideal.absNorm (∏ p ∈ t, p.asIdeal ^ n p) : ℝ) := by
      rw [map_prod, Nat.cast_prod]
      exact Finset.prod_pos fun p hp => lt_of_le_of_ne (Nat.cast_nonneg _) (hpos p hp).symm
    have hc := Real.log_le_log hs (Nat.cast_le.mpr (norm_bound hJ hd))
    rw [map_prod, Nat.cast_prod, Real.log_prod hpos] at hc
    simp only [map_pow, Nat.cast_pow, Real.log_pow] at hc
    have he : ∑ p ∈ t, cost p = ∑ v ∈ s, cost v.maximalIdeal :=
      Finset.sum_image (FinitePlace.equivHeightOneSpectrum (K := L)).injective.injOn
    change ∑ p ∈ t, cost p ≤ _ at hc
    rw [he] at hc
    unfold coefficientCost normalizedLogNorm
    rw [Finset.sum_empty, zero_add, ← Finset.sum_div]
    exact add_le_add (div_le_div_of_nonneg_right hc (by positivity)) le_rfl

end Q484.AddChange
