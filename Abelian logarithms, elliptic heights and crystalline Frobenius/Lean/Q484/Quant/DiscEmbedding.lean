import Q484.Tensor.EntryRelabel
import Q484.Scales.Absorption

namespace Q484.Quant
open Q484.Tensor Q484.Scales Filter Finset

theorem disc_stream_size {bits width w t : ℕ} {W : ℝ}
    (hw : width ≤ 2^w) (hs : 3 * (bits : ℝ) + 2 * w ≤ W) :
    Real.sqrt (Fintype.card (StationStreams bits width t)) ≤ (2 : ℝ) ^ ((t : ℝ) * W) := by
  have hc : Fintype.card (StationStreams bits width t) ≤ 2 ^ (t * (3*bits + 2*w)) := by
    simp only [StationStreams, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    calc
      _ ≤ ((2 ^ bits)^3)^t * (((2^w)^2)^t) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left hw _) _)
      _ = _ := by
        simp only [← pow_mul, ← pow_add]
        congr 1
        ring
  have hW : 0 ≤ W := le_trans (by positivity) hs
  refine (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
  calc
    _ ≤ (2 : ℝ) ^ (t * (3*bits + 2*w)) := by exact_mod_cast hc
    _ ≤ (2 : ℝ) ^ ((t : ℝ) * W) := by
      rw [← Real.rpow_natCast]
      push_cast
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hs (by positivity))
    _ ≤ _ := by
      rw [sq]
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num) (by positivity))

theorem disc_embedding_card (F : Type) [Field F] [NumberField F]
    (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good] :
    (univ.filter good).card + (univ.filter (fun σ => ¬ good σ)).card =
      Module.finrank ℚ F := by
  rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, AlgHom.card]

private theorem disc_sum {I : Type} (s : Finset I) (f : I → ℝ) {W E : ℝ}
    (hs : (s.card : ℝ) ≤ 2^W) (hf : ∀ i, f i ≤ 2^E) :
    ∑ i ∈ s, f i ≤ 2^(W+E) := by
  refine (Finset.sum_le_sum (s := s) (fun i _ => hf i)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_right hs (by positivity)

variable {F : Type} [Field F] [NumberField F] {Z : Type*} [NormedAddCommGroup Z]

/-- Both archimedean sums in the one-place trace estimate, with the same
field degree and the same bound on the unpowered tensor at all embeddings. -/
theorem disc_embedding_budget (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good]
    (X : (F →ₐ[ℚ] ℂ) → Z) {bits width w t : ℕ} {W P R B D gap : ℝ}
    (hW : 1 ≤ W) (hd : (Module.finrank ℚ F : ℝ) ≤ 2^W)
    (hw : width ≤ 2^w) (hs : 3 * (bits : ℝ) + 2 * w ≤ W)
    (hx : ∀ σ, ‖X σ‖ + 1 ≤ 2^W)
    (hgap : 0 ≤ gap) (hgap' : gap ≤ 2^(-(P * R^D)))
    (hcost : W + 3 * t * W ≤ P * R^(B-1)) :
    (∑ σ ∈ univ.filter (fun σ => ¬ good σ),
      Real.sqrt (Fintype.card (StationStreams bits width t)) * ‖X σ‖ ^ t) ≤
        (2 : ℝ) ^ (P * R^(B-1)) ∧
    (∑ σ ∈ univ.filter good,
      Real.sqrt (Fintype.card (StationStreams bits width t)) *
        (t * gap * (‖X σ‖ + 1) ^ t)) ≤
        (2 : ℝ) ^ (-(P * R^D) + 2 * P * R^(B-1)) := by
  have h0 : 0 ≤ W := zero_le_one.trans hW
  have ht : 0 ≤ (t : ℝ) * W := by positivity
  have hcard := disc_embedding_card F good
  have hg : ((univ.filter good).card : ℝ) ≤ 2^W :=
    (Nat.cast_le.mpr (Nat.le.intro hcard)).trans hd
  have hb : ((univ.filter (fun σ => ¬ good σ)).card : ℝ) ≤ 2^W :=
    (Nat.cast_le.mpr ((Nat.le_add_left _ _).trans hcard.le)).trans hd
  have hdim := disc_stream_size (t := t) hw hs
  have hpow (σ) : (‖X σ‖ + 1)^t ≤ (2 : ℝ)^((t : ℝ)*W) := by
    rw [mul_comm (t : ℝ) W, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) (hx σ) _
  have ht' : (t : ℝ) ≤ (2 : ℝ)^((t : ℝ)*W) := by
    calc
      _ ≤ (2 : ℝ)^t := by exact_mod_cast (Nat.lt_two_pow_self (n := t)).le
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_mul_of_one_le_right (by positivity) hW)
  constructor
  · refine (disc_sum _ _ (E := t*W + t*W) hb ?_).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    intro σ
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul hdim ((pow_le_pow_left₀ (norm_nonneg _)
      (le_add_of_nonneg_right zero_le_one) _).trans (hpow σ)) (by positivity) (by positivity)
  · refine (disc_sum _ _ (E := t*W + (t*W + -(P*R^D) + t*W)) hg ?_).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    intro σ
    simp only [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul hdim (mul_le_mul (mul_le_mul ht' hgap' hgap (by positivity))
      (hpow σ) (by positivity) (by positivity)) (by positivity) (by positivity)

end Q484.Quant
