import Q484.Local.LiftBall
import Q484.Local.PlaceProduct
import Q484.Division.Bounds

namespace Q484.Local
open NumberField IsDedekindDomain Module
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

def ballThreshold (K : Type*) [Field K] [NumberField K] : ℝ :=
  Real.log ((finrank ℚ K : ℝ) * Q484.Division.rootDiscr K)

theorem ballThreshold_binary (K : Type*) [Field K] [NumberField K] :
    ballThreshold K / Real.log 2 = Real.logb 2 (finrank ℚ K : ℝ) +
      Real.logb 2 |(NumberField.discr K : ℝ)| / (finrank ℚ K : ℝ) := by
  have hd : 0 < (finrank ℚ K : ℝ) := by
    exact_mod_cast (show 0 < finrank ℚ K from Module.finrank_pos)
  have hΔ : 0 < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  unfold ballThreshold Q484.Division.rootDiscr Real.logb
  change Real.log ((finrank ℚ K : ℝ) * |(NumberField.discr K : ℝ)| ^ (1 / (finrank ℚ K : ℝ))) / Real.log 2 = _
  rw [Real.log_mul hd.ne' (Real.rpow_pos_of_pos hΔ _).ne', Real.log_rpow hΔ]
  ring

/-- The finite absolute value already includes local degree. For a place
above p this ratio is the local degree divided by the global degree. -/
def ballWeight (p : ℕ) (q : HeightOneSpectrum (𝓞 K)) : ℝ :=
  (-Real.log (FinitePlace.mk q (p : K)) / finrank ℚ K) / Real.log p

theorem ballWeight_le_one (p : ℕ) [hp : Fact p.Prime] (q : HeightOneSpectrum (𝓞 K)) :
    ballWeight p q ≤ 1 := by
  classical
  have hpK : (p : K) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hs := FinitePlace.hasFiniteMulSupport hpK
  let t := insert (FinitePlace.mk q) hs.toFinset
  have ht : ∀ v : FinitePlace K, v ∉ t → v (p : K) = 1 := by
    intro v hv
    by_contra he
    exact hv (Finset.mem_insert_of_mem (hs.mem_toFinset.mpr he))
  have cost := finite_integer_binary_cost (K := K) p hp.out.ne_zero t ht
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have heq : (∑ v ∈ t, -Real.log (v (p : K)) / finrank ℚ K) = Real.log p := by
    rw [← Finset.sum_div, ← Finset.sum_div, div_right_comm] at cost
    rw [← Finset.sum_div]
    exact (div_left_inj₀ h2).mp cost
  unfold ballWeight
  rw [div_le_iff₀ (Real.log_pos (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < p)), one_mul]
  refine le_trans ?_ heq.le
  refine Finset.single_le_sum (f := fun v : FinitePlace K => -Real.log (v (p : K)) / finrank ℚ K) ?_ (show FinitePlace.mk q ∈ t from Finset.mem_insert_self _ _)
  intro v _
  refine div_nonneg (neg_nonneg.mpr (Real.log_nonpos (NonnegHomClass.apply_nonneg v _) ?_))
    (Nat.cast_nonneg _)
  exact (show IsNonarchimedean v from fun x y => map_add_le_max v x y).apply_natCast_le_one
    (by simp) (map_one v)

/-- Fan–Wan 5.2 restricted to a common archimedean radius. The finitely
many exceptional finite balls have global centres and nonzero radius
representatives. Every other finite ball is the unit ball. -/
def finiteBallApproximation (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ (s : Finset (HeightOneSpectrum (𝓞 K))) (center radius : HeightOneSpectrum (𝓞 K) → K),
    (∀ q ∈ s, radius q ≠ 0) → ∀ R : ℝ,
    ballThreshold K ≤ (∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * R) +
      ∑ q ∈ s, Real.log (FinitePlace.mk q (radius q)) / finrank ℚ K →
    ∃ x : K, (∀ q ∉ s, q.valuation K x ≤ 1) ∧
      (∀ q ∈ s, q.valuation K ((x - center q) / radius q) ≤ 1) ∧
      ∀ σ : K →+* ℂ, ‖σ x‖ ≤ Real.exp R

private theorem reverse_ball {F : Type*} [NormedField F] [Algebra K F]
    (q : HeightOneSpectrum (𝓞 K))
    (compatible : ∀ x : K, ‖algebraMap K F x‖ ≤ 1 → q.valuation K x ≤ 1)
    (x : K) (hx : q.valuation K x ≤ 1) : ‖algebraMap K F x‖ ≤ 1 := by
  by_contra! h
  obtain ⟨a, ha⟩ := q.valuation_exists_uniformizer K
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖algebraMap K F a⁻¹‖ h
  have hunit : ‖algebraMap K F (a⁻¹ / x ^ n)‖ ≤ 1 := by
    rw [map_div₀, map_pow, norm_div, norm_pow, div_le_iff₀ (pow_pos (zero_lt_one.trans h) n),
      one_mul]
    exact hn.le
  have hq := compatible _ hunit
  have hx0 : x ≠ 0 := by
    intro he
    norm_num [he] at h
  have hpos : 0 < q.valuation K (x ^ n) :=
    (q.valuation K).pos_iff.mpr (pow_ne_zero _ hx0)
  rw [map_div₀, div_le_iff₀ hpos, one_mul, map_inv₀, ha, map_pow] at hq
  have hbad := hq.trans (pow_le_one₀ (show 0 ≤ q.valuation K x from zero_le) hx)
  rw [← WithZero.exp_neg, neg_neg, ← WithZero.exp_zero, WithZero.exp_le_exp] at hbad
  norm_num at hbad

theorem ballPlaces {V : Type*} (F : V → Type*) [∀ v, NormedField (F v)]
    [∀ v, Algebra K (F v)] (p : ℕ) [hp : Fact p.Prime] (u : ℕ)
    (prime : V → HeightOneSpectrum (𝓞 K))
    (compatible : ∀ v (x : K), ‖algebraMap K (F v) x‖ ≤ 1 → (prime v).valuation K x ≤ 1)
    (dense : ∀ v, DenseRange (algebraMap K (F v)))
    (ultra : ∀ v (a b : F v), ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (fw : finiteBallApproximation K) :
    ∀ (v : V) (z : F v), ‖z‖ ≤ 1 → ∀ R : ℝ,
      ballThreshold K ≤ R + ballWeight p (prime v) * (-Real.log ((p : ℝ) ^ u)) →
      ∃ x : K, (∀ l : HeightOneSpectrum (𝓞 K), l ≠ prime v → l.valuation K x ≤ 1) ∧
        ‖algebraMap K (F v) x - z‖ ≤ ‖(p : F v) ^ u‖ ∧
        ∀ σ : K →+* ℂ, ‖σ x‖ ≤ Real.exp R := by
  classical
  intro v z _ R hR
  have hpK : (p : K) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hpF : (p : F v) ≠ 0 := by
    simpa only [map_natCast] using (map_ne_zero (algebraMap K (F v))).mpr hpK
  have hpos := norm_pos_iff.mpr (pow_ne_zero u hpF)
  obtain ⟨c, hc⟩ := Metric.denseRange_iff.mp (dense v) z _ hpos
  rw [dist_comm, dist_eq_norm] at hc
  have hlog : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < p)).ne'
  have hbudget : ballThreshold K ≤
      (∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * R) +
      ∑ q ∈ ({prime v} : Finset (HeightOneSpectrum (𝓞 K))),
        Real.log (FinitePlace.mk q ((p : K) ^ u)) / finrank ℚ K := by
    rw [← Finset.sum_mul, infinite_weight_normalized, one_mul, Finset.sum_singleton,
      map_pow, Real.log_pow]
    unfold ballWeight at hR
    rw [Real.log_pow] at hR
    refine hR.trans_eq ?_
    congr 1
    rw [neg_div, neg_div, neg_mul_neg, mul_comm (u : ℝ), ← mul_assoc,
      div_mul_cancel₀ _ hlog]
    ring
  obtain ⟨x, away, close, arch⟩ := fw {prime v} (fun _ => c) (fun _ => (p : K)^u)
    (fun _ _ => pow_ne_zero _ hpK) R hbudget
  refine ⟨x, fun l hl => away l (by simpa using hl), ?_, arch⟩
  have hclose := reverse_ball (F := F v) (prime v) (compatible v) _
    (close (prime v) (Finset.mem_singleton_self _))
  rw [map_div₀, map_sub, map_pow, map_natCast, norm_div, div_le_iff₀ hpos, one_mul] at hclose
  have hu := ultra v (algebraMap K (F v) x - algebraMap K (F v) c) (algebraMap K (F v) c - z)
  rw [sub_add_sub_cancel] at hu
  exact hu.trans (max_le hclose hc.le)

theorem integralBallPlaces {V : Type*} (F : V → Type*) [∀ v, NormedField (F v)]
    [∀ v, Algebra K (F v)] (p : ℕ) [Fact p.Prime] (u : ℕ)
    (prime : V → HeightOneSpectrum (𝓞 K))
    (compatible : ∀ v (x : K), ‖algebraMap K (F v) x‖ ≤ 1 → (prime v).valuation K x ≤ 1)
    (dense : ∀ v, DenseRange (algebraMap K (F v)))
    (ultra : ∀ v (a b : F v), ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (fw : finiteBallApproximation K) :
    ∀ (v : V) (z : F v), ‖z‖ ≤ 1 → ∀ R : ℝ,
      ballThreshold K ≤ R + ballWeight p (prime v) * (-Real.log ((p : ℝ) ^ u)) →
      ∃ x : K, IsIntegral ℤ x ∧ ‖algebraMap K (F v) x - z‖ ≤ ‖(p : F v) ^ u‖ ∧
        ∀ σ : K →+* ℂ, ‖σ x‖ ≤ Real.exp R := by
  refine integral_one_ball F p u (fun v => ballWeight p (prime v)) (ballThreshold K)
    prime compatible ultra ?_ (ballPlaces F p u prime compatible dense ultra fw)
  intro v
  have h : ∀ n : ℕ, ‖(n : F v)‖ ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (ultra v _ _).trans (max_le ih (norm_one.le))
  exact h p

end
end Q484.Local





