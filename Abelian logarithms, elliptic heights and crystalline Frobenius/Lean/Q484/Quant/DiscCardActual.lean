import Q484.Quant.DiscCard

namespace Q484.Quant
open Q484.Criterion Q484.Tensor Q484.Scales Filter NumberField
open scoped Classical

set_option maxRecDepth 4096
set_option maxHeartbeats 1700000

theorem disc_terms_card {ι F G : Type} [Fintype ι] [DecidableEq ι] [Field F] [NumberField F]
    [Field G] [NumberField G] [Algebra G F] [FiniteDimensional G F] [Algebra G ℂ]
    (places : Finset (Ideal (RingOfIntegers F))) {n m d e : ℕ}
    (hp : places.card ≤ Module.finrank ℚ F) (hf : Module.finrank ℚ F ≤ m^e)
    (hn : n ≤ m^d) :
    Fintype.card (↥places × (ι → Fin n) × (F →ₐ[G] ℂ)) ≤ m^(e+(d*Fintype.card ι+e)) := by
  have ha : Module.finrank G F ≤ Module.finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ G F]
    exact Nat.le_mul_of_pos_left _ (Module.finrank_pos)
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun,
    Fintype.card_fin, AlgHom.card, pow_add, pow_add, pow_mul]
  exact Nat.mul_le_mul (hp.trans hf) (Nat.mul_le_mul (Nat.pow_le_pow_left hn _) (ha.trans hf))

theorem aux_degree_eventually {m D : ℕ → ℕ} (h : PaperScale m D) (k : ℕ) :
    ∀ᶠ i in atTop, auxU k (m i)^110 ≤ m i := by
  have hl := exp_little (F := fun i => (auxU k (m i) : ℝ)) (G := fun i => (m i : ℝ))
    ((h.m_top.eventually (U_pos k)).mono fun _ hi => Nat.cast_pos.mpr hi)
    (tendsto_natCast_atTop_atTop.comp h.m_top)
    (((U_log k).comp_tendsto h.m_top).trans (h.log_R.trans h.log_D))
    (110 : ℕ) (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hl.def (show (0 : ℝ) < 1 by norm_num)] with i hi
  simp only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs, one_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (auxU k (m i) : ℝ)^110), Nat.abs_cast] at hi
  exact_mod_cast hi

theorem disc_actual_card {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) (d e p : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      ∀ {F G : Type} [Field F] [NumberField F] [Field G] [NumberField G]
        [Algebra G F] [FiniteDimensional G F] [Algebra G ℂ]
        (places : Finset (Ideal (RingOfIntegers F))) (b t depth deg r : ℕ),
        places.card ≤ Module.finrank ℚ F → Module.finrank ℚ F ≤ m i^e →
        b ≤ U → t ≤ U^100 → t*((depth+1)*deg)+1 ≤ m i^d → r ≤ m i^p →
        let T := ↥places × (ι → Fin (t*((depth+1)*deg)+1)) × (F →ₐ[G] ℂ)
        Fintype.card T ≤ 2^U ∧ 1 + t*(2+2*b) ≤ m i ∧
          Fintype.card (PairedIndex r (1 + t*(2+2*b)) T) ≤ 2^U := by
  let E := e + (d*Fintype.card ι+e)
  filter_upwards [h.m_top.eventually (grid_size hk E),
    h.m_top.eventually (grid_size hk (1 + (1+p+1+1+E))),
    h.m_top.eventually (eventually_ge_atTop 2), aux_degree_eventually h k,
    (U_top hk |>.comp h.m_top).eventually (eventually_ge_atTop 8)] with i hi hj hm hd hu
  intro U F G _ _ _ _ _ _ _ places b t depth deg r hp hf hb ht hn hr T
  have hc := disc_terms_card (ι := ι) (G := G) places hp hf hn
  have hdeg := (disc_degree_bound hu hb ht).trans hd
  have hdeg' : 1 + t*(2+2*b) ≤ m i^1 := by simpa using hdeg
  exact ⟨hc.trans hi, hdeg, (paired_card_polynomial hm hr hdeg' hc).trans hj⟩

end Q484.Quant
