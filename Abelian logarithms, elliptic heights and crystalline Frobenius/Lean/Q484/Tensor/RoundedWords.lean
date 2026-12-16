import Q484.Tensor.WordMap
import Q484.Smooth.RoundMatrix
import Q484.Quant.Loss

namespace Q484.Tensor
open scoped NumberField
open Q484.Smooth

variable {F K : Type*} [Field F] [NumberField F] [NormedField K]
  {I J W Z : Type*} [Fintype J]

theorem rounded_integral [IsUltrametricDist K] (σ : F →+* K) (y : 𝓞 F) :
    ‖σ (algebraMap (𝓞 F) F y)‖ ≤ 1 := by
  apply Q484.Quant.integral_norm_le_one
  let φ : F →ₐ[ℤ] K := { σ with commutes' := fun z => by simp }
  exact IsIntegral.map φ (show IsIntegral ℤ (y : F) from y.property)

-- The principal ideal in gaussianDyadicRoundIdeal and gaussianDyadicRoundMatrix.
theorem rounded_scalar (σ : F →+* K)
    (hint : ∀ y : 𝓞 F, ‖σ (algebraMap (𝓞 F) F y)‖ ≤ 1)
    {bits : ℕ} {B : ℝ} {z : F}
    (hden : 1 ≤ ‖σ (2 : F)‖ ^ bits * B)
    (hz : IdealClears (Ideal.span {(↑((2 : ℕ) ^ bits) : 𝓞 F)}) z) :
    ‖σ z‖ ≤ B := by
  obtain ⟨y, hy⟩ := hz _ (Ideal.subset_span (Set.mem_singleton _))
  have hs := hint y
  rw [← hy, map_mul, map_natCast, Nat.cast_pow, Nat.cast_ofNat, map_pow,
    norm_mul, norm_pow] at hs
  have hpos : 0 < ‖σ (2 : F)‖ ^ bits :=
    pow_pos (norm_pos_iff.mpr (show σ (2 : F) ≠ 0 from
      (map_ne_zero_iff σ σ.injective).2 (by norm_num))) _
  exact le_of_mul_le_mul_left (hs.trans hden) hpos

-- Lines 533–536. Retain the rank factorization and use the ultra inequality
-- at every inner index. The bound does not depend on the rank.
theorem rounded_words (σ : F →+* K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (hint : ∀ y : 𝓞 F, ‖σ (algebraMap (𝓞 F) F y)‖ ≤ 1)
    (s : Z → Finset W) (w : Z → W → F)
    (L : Z → Matrix I J F) (R : Z → Matrix J I F)
    {bits : ℕ} {B : ℝ} (n : ℕ) (hB : 1 ≤ B)
    (hden : 1 ≤ ‖σ (2 : F)‖ ^ bits * B)
    (hw : ∀ z k, k ∈ s z →
      IdealClears (Ideal.span {(↑((2 : ℕ) ^ bits) : 𝓞 F)}) (w z k))
    (hl : ∀ z i j, IdealClears (Ideal.span {(↑((2 : ℕ) ^ bits) : 𝓞 F)}) (L z i j))
    (hr : ∀ z i j, IdealClears (Ideal.span {(↑((2 : ℕ) ^ bits) : 𝓞 F)}) (R z i j)) :
    (∀ z k, k ∈ s z → ‖σ (w z k)‖ ≤ B) ∧
    (∀ z i j, ‖σ ((L z * R z) i j)‖ ≤ B * B ^ (n+1)) := by
  refine ⟨fun z k hk => rounded_scalar σ hint hden (hw z k hk), ?_⟩
  intro z i j
  rw [Matrix.mul_apply, map_sum]
  have h0 := zero_le_one.trans hB
  refine le_trans (b := B * B) ?_ (mul_le_mul_of_nonneg_left ?_ h0)
  · classical
    induction (Finset.univ : Finset J) using Finset.induction_on with
    | empty => simpa using mul_nonneg h0 h0
    | @insert k t hk ih =>
      rw [Finset.sum_insert hk]
      refine (ultra _ _).trans (max_le ?_ ih)
      rw [map_mul, norm_mul]
      exact mul_le_mul (rounded_scalar σ hint hden (hl z i k))
        (rounded_scalar σ hint hden (hr z k j)) (norm_nonneg _) h0
  · rw [pow_succ]
    exact le_mul_of_one_le_left h0 (one_le_pow₀ hB)

theorem rounded_denominator (σ : F →+* K) (bits : ℕ) {B : ℝ}
    (hb : (‖σ (2 : F)‖⁻¹) ^ bits ≤ B) :
    1 ≤ ‖σ (2 : F)‖ ^ bits * B := by
  have hn : σ (2 : F) ≠ 0 := (map_ne_zero_iff σ σ.injective).2 (by norm_num)
  rw [inv_pow] at hb
  have hp := pow_pos (norm_pos_iff.mpr hn) bits
  simpa only [mul_inv_cancel₀ hp.ne'] using mul_le_mul_of_nonneg_left hb hp.le

end Q484.Tensor
