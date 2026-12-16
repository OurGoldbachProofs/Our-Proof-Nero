import Q484.TraceNext.GridShape

namespace Q484.TraceNext
open Filter Q484.Scales Q484.Tensor

/-- Relative padding is measured using the enlarged state. This keeps
the loss linear in the number of selections. -/
private theorem paddingPower {x e : ℝ} (hx : 1 ≤ x) (he : 0 ≤ e)
    (hb : x ≤ 1+e) (n : ℕ) : x^n - 1 ≤ x^n * ((n:ℝ)*e) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  induction n with
  | zero => simp
  | succ n ih =>
    have h := le_mul_of_one_le_left he (one_le_pow₀ hx (n := n+1))
    rw [pow_succ] at h ⊢
    push_cast
    linarith only [mul_le_mul_of_nonneg_right ih hx0,h,hb]

set_option maxHeartbeats 1000000 in
theorem tilePadding {Core A I X : Type} [Fintype Core] [Fintype A] [Fintype I] [Fintype X]
    {H N b n : ℕ} {R Q volume : ℝ} (hr : 1 ≤ R) (hn : (n:ℝ) ≤ R)
    (hq : 0<Q) (hv : 0<volume) (hc : Q/volume ≤ R^(-(16:ℝ)))
    (hcore : Fintype.card Core = H) (hx : Fintype.card X = H*(N^b)^n)
    (hi : (Fintype.card I:ℝ) = (⌈volume / Q⌉₊:ℝ)^n)
    (ha : (Fintype.card A:ℝ) = ((N:ℝ)^b * Q / volume)^n) :
    Fintype.card X ≤ Fintype.card ((Core × A) × I) ∧
      ((Fintype.card ((Core × A) × I) - Fintype.card X:ℕ):ℝ) * R^3 ≤
        Fintype.card ((Core × A) × I) := by
  let x := (⌈volume / Q⌉₊:ℝ)*Q/volume
  have hx1 : 1 ≤ x := by
    unfold x
    rw [le_div_iff₀ hv,one_mul]
    exact (div_le_iff₀ hq).mp (Nat.le_ceil _)
  have hx2 : x ≤ 1+Q/volume := by
    unfold x
    rw [div_le_iff₀ hv,add_mul,one_mul,div_mul_cancel₀ _ hv.ne']
    refine (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity :
      0 ≤ volume/Q)).le hq.le).trans ?_
    rw [add_mul,div_mul_cancel₀ _ hq.ne',one_mul]
  have hdim : (Fintype.card ((Core × A) × I):ℝ) = (Fintype.card X:ℝ)*x^n := by
    rw [Fintype.card_prod,Fintype.card_prod,hcore,hx]
    push_cast
    rw [ha,hi,mul_assoc,← mul_pow,mul_assoc,← mul_pow]
    unfold x
    ring
  have hle : Fintype.card X ≤ Fintype.card ((Core × A) × I) := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [hdim]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx1)
  have hr0 : 0 < R := zero_lt_one.trans_le hr
  have hbudget : (n:ℝ)*(Q/volume)*R^3 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hn hc (by positivity) hr0.le)
      (by positivity : 0 ≤ R^3)).trans ?_
    rw [Real.rpow_neg hr0.le,show (16:ℝ) = ((16:ℕ):ℝ) by norm_num,Real.rpow_natCast,
      mul_right_comm,← pow_succ',← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact pow_le_pow_right₀ hr (by decide)
  refine ⟨hle,?_⟩
  rw [Nat.cast_sub hle, hdim, ← mul_sub_one, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_right (paddingPower hx1 (by positivity) hx2 n)
    (by positivity : 0 ≤ R^3)).trans ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_right (pow_nonneg (zero_le_one.trans hx1) n) hbudget

/- The grid shape contains the actual number of copies and modes. The
unexpanded physical state has H times N^m positions since m=b*n. -/
set_option maxHeartbeats 1800000 in
theorem gridPadding {M D : ℕ → ℕ} (h : PaperScale M D) {k : ℕ} (hk : 0 < k)
    {η : ℝ} (hη : 0 < η) (b : ℕ) (β : ℝ) :
    ∀ᶠ i in atTop, ∀ (Core A I X : Type) [Fintype Core] [Fintype A] [Fintype I] [Fintype X]
      (H m N s : ℕ), GridShape b (M i) (D i) k H m N s
        (Fintype.card A) (Fintype.card I) (Fintype.card Core) η β →
      Fintype.card X = H*N^m →
      Fintype.card X ≤ Fintype.card ((Core × A) × I) ∧
      ((Fintype.card ((Core × A) × I) - Fintype.card X:ℕ):ℝ) * smoothR (M i)^3 ≤
        Fintype.card ((Core × A) × I) := by
  obtain ⟨_,_,hsc⟩ := dimension_scales h hk hη b 8
  filter_upwards [hsc,h.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1),
    (h.U_R k 1 one_pos).bound one_pos] with i hs hd hr hu
  intro Core A I X _ _ _ _ H m N s shape hX
  obtain ⟨_,_,_,hcore,_,_,n,w,x,t,v,hw,hwb,hx,ht,hv,hb,rfl,_,hmU,_,hi,ha⟩ := shape
  have hr' : 1 ≤ smoothR (M i) := hr
  have hd' : 1 ≤ (D i : ℝ) := by exact_mod_cast hd
  have hu' : (auxU k (M i):ℝ) ≤ smoothR (M i) := by
    simpa only [Real.rpow_one,Real.norm_eq_abs,Nat.abs_cast,
      abs_of_pos (smoothR_pos _),one_mul] using hu
  have hn : (n:ℝ) ≤ smoothR (M i) := by
    have hnb : n ≤ b*n := Nat.le_mul_of_pos_left n (hw.trans_le hwb)
    exact (Nat.cast_le.mpr (hnb.trans hmU)).trans hu'
  obtain ⟨_,hq,hQ⟩ := gain_rectangle x n hw hx hd' ht hη.le hv hb
  rw [pow_mul] at hX
  refine tilePadding hr' hn hq hv ?_ hcore hX hi ha
  have hR := smoothR_pos (M i)
  apply (Real.log_le_log_iff (div_pos hq hv) (by positivity)).mp
  rw [Real.log_rpow (smoothR_pos _)]
  refine hQ.trans ?_
  have hs' : 8 * Real.log (smoothR (M i)) ≤
      (η / 2 * Real.log (D i : ℝ) - b) / 2 - 1 := hs.1
  linarith only [hs',(Nat.cast_le.mpr hwb : (w:ℝ) ≤ b)]

end Q484.TraceNext
