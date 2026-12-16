import Q484.Quant.DiscEmbedding

namespace Q484.Quant
open Q484.Tensor Q484.Scales Filter Finset

/-- Uniform in the actual precision P and in every tensor power up
to a fixed power of the auxiliary scale. -/
theorem disc_embedding_scale {m d : ℕ → ℕ} (h : PaperScale m d)
    (k A : ℕ) {a c B : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hB : c + 3 ≤ B) :
    ∀ᶠ n in atTop, ∀ (P : ℝ) (t : ℕ), precision a (m n) (d n) ≤ P →
      t ≤ (auxU k (m n))^A →
      let W := precision a (m n) (d n) * smoothR (m n)^c
      1 ≤ W ∧ W + 3 * t * W ≤ P * smoothR (m n)^(B-1) := by
  filter_upwards [h.m_top.eventually (eventually_ge_atTop 1),
    h.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 4),
    (h.U_R k A (show (0 : ℝ) < 1 by norm_num)).def (show (0 : ℝ) < 1 by norm_num)]
    with n hm hd hr hu
  intro P t hp ht W
  let R := smoothR (m n)
  have hr4 : 4 ≤ R := hr
  have hr1 : 1 ≤ R := by linarith
  have hr0 : 0 < R := smoothR_pos _
  have hm1 : (1:ℝ) ≤ m n := by exact_mod_cast hm
  have hd1 : (1:ℝ) ≤ d n := by exact_mod_cast hd
  have hp1 : 1 ≤ precision a (m n) (d n) :=
    one_le_mul_of_one_le_of_one_le hm1 (Real.one_le_rpow hd1 (by positivity))
  have hw1 : 1 ≤ W := one_le_mul_of_one_le_of_one_le hp1 (Real.one_le_rpow hr1 hc)
  have hu' : ((auxU k (m n) : ℝ)^A) ≤ R := by
    rw [Real.rpow_natCast, Real.rpow_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), abs_of_pos (smoothR_pos _)] at hu
    exact hu
  have ht' : (t : ℝ) ≤ R := le_trans (by exact_mod_cast ht) hu'
  refine ⟨hw1, ?_⟩
  calc
    _ = W * (1 + 3 * t) := by ring
    _ ≤ W * (R * R) := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    _ = precision a (m n) (d n) * R^(c + 2) := by
      rw [Real.rpow_add hr0, Real.rpow_two, sq, ← mul_assoc (precision a (m n) (d n)) (R^c)]
    _ ≤ _ := mul_le_mul hp (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith))
      (by positivity) (by linarith)

theorem disc_embedding_eventual {m d : ℕ → ℕ} (h : PaperScale m d)
    (k A : ℕ) {a c B : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hB : c + 3 ≤ B) :
    ∀ᶠ n in atTop, ∀ (P : ℝ) (t : ℕ), precision a (m n) (d n) ≤ P →
      t ≤ (auxU k (m n))^A →
      let R := smoothR (m n)
      let W := precision a (m n) (d n) * R^c
      ∀ {F : Type} [Field F] [NumberField F] {Z : Type*} [NormedAddCommGroup Z]
        (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good]
        (X : (F →ₐ[ℚ] ℂ) → Z) {bits width w : ℕ} {D gap : ℝ},
        (Module.finrank ℚ F : ℝ) ≤ 2^W → width ≤ 2^w → 3 * (bits : ℝ) + 2 * w ≤ W →
        (∀ σ, ‖X σ‖ + 1 ≤ 2^W) → 0 ≤ gap → gap ≤ 2^(-(P * R^D)) →
        (∑ σ ∈ univ.filter (fun σ => ¬ good σ),
          Real.sqrt (Fintype.card (StationStreams bits width t)) * ‖X σ‖ ^ t) ≤
            (2 : ℝ) ^ (P * R^(B-1)) ∧
        (∑ σ ∈ univ.filter good, Real.sqrt (Fintype.card (StationStreams bits width t)) *
          (t * gap * (‖X σ‖ + 1) ^ t)) ≤
            (2 : ℝ) ^ (-(P * R^D) + 2 * P * R^(B-1)) := by
  filter_upwards [disc_embedding_scale h k A ha hc hB] with n hn
  intro P t hp ht R W F _ _ Z _ good _ X bits width w D gap hd hw hs hx hg hg'
  exact disc_embedding_budget good X (hn P t hp ht).1 hd hw hs hx hg hg' (hn P t hp ht).2

end Q484.Quant
