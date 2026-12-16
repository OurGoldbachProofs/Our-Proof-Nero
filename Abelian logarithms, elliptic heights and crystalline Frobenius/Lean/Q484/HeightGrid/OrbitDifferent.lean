import Q484.HeightGrid.OrbitTraceIdeal
import Q484.Division.Ramification

namespace Q484.Height
open NumberField IsDedekindDomain
open scoped Pointwise

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

set_option maxHeartbeats 2000000

theorem orbit_trace_power (v : Ideal (𝓞 K)) [v.IsMaximal] (hv : v ≠ ⊥)
    (w : Ideal (𝓞 L)) [w.IsPrime] [w.LiesOver v] (n : ℕ)
    (h : differentIdeal (𝓞 K) (𝓞 L) ≤ w ^ (w.ramificationIdx (𝓞 K) * n)) :
    (Module.finrank K L : 𝓞 K) ∈ v ^ n := by
  classical
  have : IsGaloisGroup Gal(L/K) (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing Gal(L/K) (𝓞 K) (𝓞 L) K L
  apply orbit_trace_ideal K L _ (pow_ne_zero n hv)
  rw [Ideal.map_pow, Ideal.map_algebraMap_eq_finsetProd_pow hv, ← Finset.prod_pow]
  simp_rw [← pow_mul]
  rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · refine le_iInf fun P => le_iInf fun hP => ?_
    rw [Set.mem_toFinset] at hP
    have : P.IsPrime := hP.1
    have : P.LiesOver v := hP.2
    rw [← Ideal.ramificationIdx_eq_of_isGaloisGroup v w P (L ≃ₐ[K] L)]
    obtain ⟨σ, rfl⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v w P (L ≃ₐ[K] L)
    have he := orbit_different_le_smul K L σ _ h
    change differentIdeal (𝓞 K) (𝓞 L) ≤
      Ideal.map (MulSemiringAction.toRingHom _ _ σ) (w ^ (w.ramificationIdx (𝓞 K) * n)) at he
    rw [Ideal.map_pow] at he
    exact he
  · intro P hP Q hQ hne
    change P ∈ (v.primesOver (𝓞 L)).toFinset at hP
    change Q ∈ (v.primesOver (𝓞 L)).toFinset at hQ
    rw [Set.mem_toFinset] at hP hQ
    have : P.IsPrime := hP.1
    have : P.LiesOver v := hP.2
    have : Q.IsPrime := hQ.1
    have : Q.LiesOver v := hQ.2
    have : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P v
    have : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q v
    exact (Ideal.isCoprime_of_isMaximal hne).pow

theorem orbit_different_dvd (T : Finset ℕ) (hu : Q484.Division.unramifiedOutside K L T) :
    differentIdeal (𝓞 K) (𝓞 L) ∣
      Ideal.span {((Module.finrank K L * ∏ q ∈ T, q : ℕ) : 𝓞 L)} := by
  classical
  have hd : differentIdeal (𝓞 K) (𝓞 L) ≠ 0 := differentIdeal_ne_bot
  rw [Ideal.dvd_iff_le, ← Ideal.iInf_maxPowDividing_eq hd]
  refine le_iInf fun W => ?_
  have hle := iInf_le (fun V : HeightOneSpectrum (𝓞 L) =>
    V.maxPowDividing (differentIdeal (𝓞 K) (𝓞 L))) W
  rw [Ideal.iInf_maxPowDividing_eq hd] at hle
  unfold HeightOneSpectrum.maxPowDividing at hle ⊢
  generalize (Associates.mk W.asIdeal).count
    (Associates.mk (differentIdeal (𝓞 K) (𝓞 L))).factors = d at hle ⊢
  by_cases hzero : d = 0
  · simp [hzero]
  let v := W.asIdeal.under (𝓞 K)
  have hv : v ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot W.ne_bot
  have : v.IsPrime := Ideal.IsPrime.under _ _
  have hvm : v.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hv
  have : NeZero v := ⟨hv⟩
  have : W.asIdeal.LiesOver v := by unfold v; infer_instance
  let q := (v.under ℤ).absNorm
  have hq : q ∈ T := by
    by_contra hq
    have he := hu q (Nat.absNorm_under_prime v) hq v hvm (by unfold q; infer_instance)
      W.asIdeal inferInstance inferInstance
    have hm : Ideal.map (algebraMap (𝓞 K) (𝓞 L)) v ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hv
    obtain ⟨Q, h₁, h₂⟩ := Ideal.eq_prime_pow_mul_coprime hm W.asIdeal
    rw [← Ideal.IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count hm
      W.isPrime W.ne_bot, he, pow_one] at h₂
    exact not_dvd_differentIdeal_of_isCoprime (𝓞 K) W.asIdeal Q
      (Ideal.isCoprime_iff_sup_eq.mpr h₁) h₂.symm
      (Ideal.dvd_iff_le.mpr (hle.trans (Ideal.pow_le_self hzero)))
  let e := W.asIdeal.ramificationIdx (𝓞 K)
  have he : 0 < e := W.asIdeal.ramificationIdx_pos (𝓞 K)
  have hn := orbit_trace_power K L v hv W.asIdeal (d / e)
    (hle.trans (Ideal.pow_le_pow_right (Nat.mul_div_le _ _)))
  have hqv : (q : 𝓞 K) ∈ v := Int.absNorm_under_mem v
  have ht : ((∏ p ∈ T, p : ℕ) : 𝓞 K) ∈ v := by
    obtain ⟨r,hr⟩ := Finset.dvd_prod_of_mem (fun p : ℕ => p) hq
    rw [hr, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ hqv
  have hx := Ideal.mul_mem_mul hn ht
  rw [← pow_succ] at hx
  have hy := Ideal.mem_map_of_mem (algebraMap (𝓞 K) (𝓞 L)) hx
  rw [Ideal.map_pow, map_mul, map_natCast, map_natCast] at hy
  have hz : v.map (algebraMap (𝓞 K) (𝓞 L)) ≤ W.asIdeal ^ e := by
    unfold e
    rw [← Ideal.ramificationIdx'_eq_ramificationIdx v W.asIdeal hv]
    exact Ideal.le_pow_ramificationIdx'
  rw [Ideal.span_singleton_le_iff_mem, Nat.cast_mul]
  have hb := Ideal.pow_right_mono hz (d / e + 1)
  rw [← pow_mul] at hb
  have hbound : d ≤ e * (d / e + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mod_add_div d e
    have := Nat.mod_lt d he
    omega
  exact (hb.trans (Ideal.pow_le_pow_right hbound)) hy

end Q484.Height
