import Q484.Readout.LetterJetError

namespace Q484.ChartFull
open Q484.Scales Filter

theorem interior_rate {m D : ℕ → ℕ} (h : PaperScale m D)
    (v d n : ℕ) (hd : 42 ≤ d) (T : ℝ) (ht : T ≤ d) :
    ∀ᶠ j in atTop,
      let R := smoothR (m j)
      let M := ⌈(m j : ℝ) * R ^ ((d+1:ℕ):ℝ)⌉₊
      ∀ J ≤ jetOrder (m j), ∀ S : Finset (Fin n → ℕ), (∀ k ∈ S, (∑ l, k l) ≤ J) →
        S.card * ((1/2 : ℝ)^(M/2) / (1 / R^v)^J) ≤ (1/2 : ℝ)^⌈(m j:ℝ)*R^T⌉₊ := by
  filter_upwards [Q484.Readout.letterJetError h (α := 0) le_rfl v d (.inr hd),
    h.jet_order, (smooth_top.comp h.m_top).eventually (eventually_ge_atTop (8*(n:ℝ)+8)),
    h.m_top.eventually (eventually_ge_atTop 1)] with j hjet hj hr hm
  intro R M J hJ S hS
  have hR : 8*(n:ℝ)+8 ≤ R := hr
  have hr1 : 1 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm1 : (1:ℝ) ≤ m j := by exact_mod_cast hm
  have hcard : S.card ≤ 2^(J*n) := by
    have hk (k : ↥S) (l : Fin n) : k.val l ≤ J :=
      (Finset.single_le_sum (f := k.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans
        (hS _ k.property)
    let f : ↥S → Fin n → Fin (J+1) := fun k l => ⟨k.val l, Nat.lt_succ_of_le (hk k l)⟩
    have hf : Function.Injective f := by
      intro a b hab
      exact Subtype.ext (funext fun l => congrArg Fin.val (congrFun hab l))
    have hc := Fintype.card_le_of_injective f hf
    rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hc
    rw [pow_mul]
    exact hc.trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := J)) n)
  have hM : 4*(J*n + ⌈(m j:ℝ)*R^T⌉₊) ≤ M := by
    have hJ' : (J:ℝ) ≤ 2 * (m j:ℝ) * R^d :=
      ((Nat.cast_le.mpr hJ).trans hj.2).trans (by gcongr; omega)
    have hx : 1 ≤ (m j:ℝ)*R^d := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ hr1)
    have ht' : R^T ≤ R^d := by
      simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hr1 ht
    have hc : (⌈(m j:ℝ)*R^T⌉₊:ℝ) ≤ 2*(m j:ℝ)*R^d := by
      have hr0 := zero_le_one.trans hr1
      linarith [Nat.ceil_lt_add_one (show 0 ≤ (m j:ℝ)*R^T by positivity),
        mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (m j))]
    have hb : (4:ℝ)*((J:ℝ)*n + ⌈(m j:ℝ)*R^T⌉₊) ≤ (M:ℝ) := by
      refine le_trans ?_ (Nat.le_ceil ((m j:ℝ)*R^((d+1:ℕ):ℝ)))
      rw [Real.rpow_natCast,pow_succ]
      linarith [mul_le_mul_of_nonneg_right hJ' (Nat.cast_nonneg (α := ℝ) n),
        mul_le_mul_of_nonneg_left hR (zero_le_one.trans hx)]
    exact_mod_cast hb
  simp only [precision,mul_zero, Real.rpow_zero,mul_one] at hjet
  refine (mul_le_mul (Nat.cast_le.mpr hcard) (hjet J hJ) (by positivity) (by positivity)).trans ?_
  rw [Nat.cast_pow,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (show J*n + ⌈(m j:ℝ)*R^T⌉₊ ≤ M/4 by omega)) (by positivity : (0:ℝ) ≤ 2^(J*n))).trans ?_
  rw [pow_add,← mul_assoc,← mul_pow]
  norm_num

end Q484.ChartFull
