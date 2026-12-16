import Q484.AddChange.IdealEnvelope
import Q484.AddChange.LetterSum
import Q484.Tensor.UniformWave

namespace Q484.Local
open NumberField IsDedekindDomain Q484.Smooth Q484.Division Q484.AddChange Q484.Tensor MvPolynomial
variable {L : Type*} [Field L] [NumberField L]

/- Local variant of AddChange.IdealEnvelope. The clearing ideal may depend
on the row. Only its order at the place under consideration is charged. -/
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

theorem registerFiniteCost (J : Ideal (𝓞 L)) (hJ : J ≠ ⊥)
    (a : InfinitePlace L → ℝ) :
    ∃ f : FinitePlace L → ℝ, (∀ v, 0 ≤ f v) ∧
      (∀ v : FinitePlace L, ∀ D : Ideal (𝓞 L),
        (∀ n : ℕ, D ≤ v.maximalIdeal.asIdeal ^ n → J ≤ v.maximalIdeal.asIdeal ^ n) →
        ∀ z, IdealClears D z → v z ≤ Real.exp (f v)) ∧
      ∀ s, coefficientCost s f a ≤ normalizedLogNorm J + coefficientCost ∅ (fun _ => 0) a := by
  classical
  choose n hle hn using prime_order J hJ
  let cost := fun p : HeightOneSpectrum (𝓞 L) =>
    (n p : ℝ) * Real.log (Ideal.absNorm p.asIdeal : ℝ)
  refine ⟨fun v => cost v.maximalIdeal, ?_, ?_, ?_⟩
  · intro v
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
      exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le))
  · intro v D hd z hz
    have h := prime_bound D v.maximalIdeal (n v.maximalIdeal)
      (fun he => hn _ (hd _ he)) z hz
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

theorem registerCost {I V R : Type} {m₀ s₀ : ℕ} (y : ℝ)
    (raw : (Fin (m₀*s₀) × Bool) → ℤ → Matrix (I × R) (I × R) (MvPolynomial V L))
    (D : I → Ideal (𝓞 L)) (hD : ∀ i, D i ≠ ⊥)
    (A : I → InfinitePlace L → ℝ) (hA : ∀ i v, 0 ≤ A i v)
    (Hrow : ℝ) (hc : ∀ i, normalizedLogNorm (D i) +
      coefficientCost ∅ (fun _ => 0) (A i) ≤ Hrow)
    (clear : ∀ i (u : waveDomain m₀ s₀ y) k r d,
      IdealClears (D i) ((raw u.1.1 u.1.2 (i,k) (i,r)).coeff d))
    (arch : ∀ i (v : InfinitePlace L) (u : waveDomain m₀ s₀ y) k r d,
      ‖v.embedding ((raw u.1.1 u.1.2 (i,k) (i,r)).coeff d)‖ ≤ Real.exp (A i v))
    (J : Ideal (𝓞 L)) (hJ : J ≠ ⊥) (a : InfinitePlace L → ℝ) (ha : ∀ v, 0 ≤ a v)
    (good : FinitePlace L → I → Prop) (good' : InfinitePlace L → I → Prop)
    (hf : ∀ v i, good v i → ∀ n : ℕ, D i ≤ v.maximalIdeal.asIdeal ^ n →
      J ≤ v.maximalIdeal.asIdeal ^ n)
    (hi : ∀ v i, good' v i → A i v ≤ a v) :
    (∀ i, jointEnvelope (K := L) (fun z => ∃ u : waveDomain m₀ s₀ y, ∃ k r d,
      (raw u.1.1 u.1.2 (i,k) (i,r)).coeff d = z) Hrow) ∧
    ∃ f : FinitePlace L → ℝ, ∃ b : InfinitePlace L → ℝ,
      (∀ v, 0 ≤ f v) ∧ (∀ v, 0 ≤ b v) ∧
      (∀ (v : FinitePlace L) (u : waveDomain m₀ s₀ y) d i, good v i → ∀ k r,
        v ((raw u.1.1 u.1.2 (i,k) (i,r)).coeff d) ≤ (2 : ℝ) ^ f v) ∧
      (∀ (v : InfinitePlace L) (u : waveDomain m₀ s₀ y) d i, good' v i → ∀ k r,
        ‖v.embedding ((raw u.1.1 u.1.2 (i,k) (i,r)).coeff d)‖ ≤ (2 : ℝ) ^ b v) ∧
      ∀ s, coefficientCost s f b ≤
        (normalizedLogNorm J + coefficientCost ∅ (fun _ => 0) a) / Real.log 2 := by
  constructor
  · intro i
    refine (ideal_joint_envelope (D i) (hD i) (fun z => ∃ u : waveDomain m₀ s₀ y, ∃ k r d,
      (raw u.1.1 u.1.2 (i,k) (i,r)).coeff d = z) ?_ (A i) (hA i) ?_).mono
      (fun _ h => h) (hc i)
    · rintro _ ⟨u,k,r,d,rfl⟩
      exact clear i u k r d
    · rintro v _ ⟨u,k,r,d,rfl⟩
      exact arch i v u k r d
  obtain ⟨f,h0,h1,h2⟩ := registerFiniteCost J hJ a
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have he (x : ℝ) : (2 : ℝ) ^ (x / Real.log 2) = Real.exp x := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_cancel₀ _ hp.ne']
  refine ⟨fun v => f v / Real.log 2, fun v => a v / Real.log 2,
    fun v => div_nonneg (h0 v) hp.le, fun v => div_nonneg (ha v) hp.le, ?_, ?_, ?_⟩
  · intro v u d i hg k r
    rw [he]
    exact h1 v (D i) (hf v i hg) _ (clear i u k r d)
  · intro v u d i hg k r
    rw [he]
    exact (arch i v u k r d).trans (Real.exp_le_exp.mpr (hi v i hg))
  · intro s
    refine le_trans ?_ (div_le_div_of_nonneg_right (h2 s) hp.le)
    unfold coefficientCost
    rw [add_div, Finset.sum_div, Finset.sum_div]
    exact le_of_eq (congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by ring)
      (Finset.sum_congr rfl fun _ _ => by ring))


/-- Source-labelled output of AddChange.letterFamily, including inverse
shifts, restricted to the coefficients read by the register. -/
theorem registerRowsOfLetterFamily {I V R W Y X : Type} {m₀ s₀ : ℕ} (y : ℝ)
    (raw : (Fin (m₀*s₀) × Bool) → ℤ → Matrix (I × R) (I × R) (MvPolynomial V L))
    (source : W → Y → X) (U : W → Matrix Y Y L) (row : I → X) (H : ℝ)
    (h : ∀ x, jointEnvelope (K := L)
      (fun q => ∃ w i j, source w i = x ∧ U w i j = q) H)
    (read : ∀ i (u : waveDomain m₀ s₀ y) k r d, ∃ w a b, source w a = row i ∧
      U w a b = (raw u.1.1 u.1.2 (i,k) (i,r)).coeff d) :
    ∀ i, jointEnvelope (K := L) (fun z => ∃ u : waveDomain m₀ s₀ y, ∃ k r d,
      (raw u.1.1 u.1.2 (i,k) (i,r)).coeff d = z) H := by
  intro i
  refine (h (row i)).mono ?_ le_rfl
  rintro _ ⟨u,k,r,d,rfl⟩
  exact read i u k r d

end Q484.Local
