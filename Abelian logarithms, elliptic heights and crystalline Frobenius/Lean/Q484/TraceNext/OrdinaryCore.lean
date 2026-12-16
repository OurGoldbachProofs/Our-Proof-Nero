import Q484.Compression.BoxGrowth
import Q484.Scales.Absorption

namespace Q484.TraceNext
open Q484.Scales Q484.Smooth Q484.Compression Real Filter
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

private theorem radius_le {M D : ℕ → ℕ} (h : PaperScale M D) (z : ℝ) :
    ∀ᶠ i in atTop, smoothR (M i)^z ≤ (M i : ℝ) := by
  filter_upwards [h.precision_square 0 z, h.m_top.eventually (eventually_gt_atTop 0)]
    with i he hm
  simp only [precision, mul_zero, Real.rpow_zero, mul_one, sq] at he
  exact le_of_mul_le_mul_left he (by exact_mod_cast hm : (0 : ℝ) < M i)

private theorem passiveCap {H f : ℕ} {R β m : ℝ}
    (hm : 1 ≤ m) (hr : 1 ≤ R) (hrm : R ≤ m) (hf : (f : ℝ) ≤ m)
    (hβ : β ≤ m * log 2)
    (hh : log (H : ℝ) ≤ (f : ℝ) * (β * log R)) :
    (H : ℝ) ≤ (2 : ℝ)^(m^3) := by
  by_cases hz : H = 0
  · subst H; simp only [Nat.cast_zero]; positivity
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h0 : 0 ≤ m := zero_le_one.trans hm
  have hl : 0 ≤ log R := log_nonneg hr
  apply (log_le_log_iff (by positivity : (0 : ℝ) < H) (by positivity)).mp
  rw [log_rpow (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ (f : ℝ) * (β * log R) := hh
    _ ≤ (f : ℝ) * ((m * log 2) * log R) := by gcongr
    _ ≤ m * ((m * log 2) * m) := by
      have hlog : log R ≤ m := by linarith [log_le_sub_one_of_pos (zero_lt_one.trans_le hr)]
      gcongr
    _ = _ := by ring

private theorem rightCap {f J n : ℕ} {m d w g c P : ℝ}
    (hm : 4 ≤ m) (hf : (f : ℝ) ≤ m) (hj : (J : ℝ) ≤ m^3)
    (hd : 0 ≤ d) (hw : 0 ≤ w) (hg : 0 ≤ g) (hc : 0 ≤ c) (hp : 0 ≤ P)
    (hD : d ≤ (2 : ℝ)^(m^2)) (hW : w ≤ (2 : ℝ)^(m^3))
    (hG : g ≤ (2 : ℝ)^(m^2)) (hC : c ≤ (2 : ℝ)^(m^2))
    (hn : (n : ℝ) ≤ (2 : ℝ)^(m^2)) (hP : P ≤ (2 : ℝ)^(m^2)) :
    d^f * w * (max 1 (g * (c * ((n : ℝ) * P))))^J ≤ (2 : ℝ)^(m^8) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h1 : 1 ≤ m := by linarith
  have hbase : max 1 (g * (c * ((n : ℝ) * P))) ≤ (2 : ℝ)^(4*m^2) := by
    refine max_le (Real.one_le_rpow (by norm_num) (by positivity)) ?_
    rw [show 4*m^2 = m^2 + (m^2 + (m^2 + m^2)) by ring,
      Real.rpow_add h2, Real.rpow_add h2, Real.rpow_add h2]
    gcongr
  calc
    _ ≤ ((2 : ℝ)^(m^2))^f * (2 : ℝ)^(m^3) * ((2 : ℝ)^(4*m^2))^J := by gcongr
    _ = (2 : ℝ)^(m^2 * f + m^3 + 4*m^2 * J) := by
      rw [← Real.rpow_mul_natCast h2.le, ← Real.rpow_mul_natCast h2.le,
        ← Real.rpow_add h2, ← Real.rpow_add h2]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have h6 : 6 ≤ m^3 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hm 3
        norm_num at h
        linarith
      linarith only [mul_le_mul_of_nonneg_left hf (sq_nonneg m),
        mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 4*m^2),
        pow_le_pow_right₀ h1 (by decide : 3 ≤ 5),
        mul_le_mul_of_nonneg_right h6 (by positivity : 0 ≤ m^5)]

/-- The two letter bounds, passive core and word cap for localChain.
The logarithmic hypothesis is the conclusion of box_register_dimensions. -/
theorem ordinaryCore {M D : ℕ → ℕ} (h : PaperScale M D)
    (a z z₁ C β : ℝ) (r : ℕ) :
    ∀ᶠ i in atTop,
      let m := M i
      let R := smoothR m
      ∀ J : ℕ, 0 < J → J ≤ jetOrder m →
      let b := (2 : ℝ)^(m^8)
      let Y := (2 : ℝ)^(m^10)
      ∀ {σ Ξ X D₀ κ W : Type} [Fintype σ] [DecidableEq σ]
        {n₀ k d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
        [Fintype X] [DecidableEq X] [Fintype D₀] [DecidableEq D₀]
        [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
        [∀ j, NeZero (N * q j)] (u : BoxInputs Ξ X D₀ κ W k m J d₀ N full q)
        (n : ℕ) (P Pwide : ℝ),
        Pwide ≤ precision a m (D i) → 0 ≤ P → P ≤ (2 : ℝ)^(R^z₁) →
        (n : ℝ) ≤ (2 : ℝ)^((m : ℝ)*R^C) →
        (Fintype.card D₀ : ℝ) ≤ (2 : ℝ)^(R^z) →
        (Fintype.card κ : ℝ) ≤ (2 : ℝ)^(R^z) →
        ((fullᶜ).card : ℝ) ≤ (2 : ℝ)^(R^z) → (full.card : ℝ) ≤ R^z →
        log (Fintype.card (JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))) : ℝ) ≤
          (full.card : ℝ) * (β * log R) →
        (∀ ξ L, u.letter ξ = .inl L → ∀ i j, ‖L i j‖ ≤ (2 : ℝ)^(Pwide * R^z)) →
        (∀ ξ L, u.letter ξ = .inl L → ∀ i j, ‖L i j‖ ≤ b) ∧
        (Fintype.card ((↥full → D₀) × (W × (Fin k → Fin N))) : ℝ) *
          (max 1 ((fullᶜ).card * ((Fintype.card κ : ℝ) * ((n : ℝ) * P))))^J ≤ b ∧
        (Fintype.card (JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))) : ℝ) ≤ b ∧
        b^(2*r+4) ≤ Y := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [h.precision_square a z, h.precision_square 0 C, radius_le h z,
    radius_le h z₁, radius_le h 1, radius_le h 40, h.jet_order,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1),
    h.m_top.eventually (eventually_ge_atTop (2*r+4)),
    (tendsto_natCast_atTop_atTop.comp h.m_top).eventually (eventually_ge_atTop (β / log 2))]
    with i hwide hc hz hz₁ hr h40 hJ hr1 hm hβ
  intro m R J hj0 hjet b Y σ Ξ X D₀ κ W _ _ n₀ k d₀ N full q _ _ _ _ _ _ _ _ _ _ u n P Pwide
    hw hp hP hn hD hκ hg hf hpass hleft
  have hm4 : 4 ≤ m := by change 2*r+4 ≤ m at hm; omega
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hm' : 4 ≤ (m : ℝ) := by exact_mod_cast hm4
  have hr' : 1 ≤ R := hr1
  have hR : R ≤ m := by simpa only [Real.rpow_one] using hr
  have hR40 : R^40 ≤ (m : ℝ) := by
    simpa only [← Real.rpow_natCast, Nat.cast_ofNat] using h40
  have hj : (J : ℝ) ≤ (m : ℝ)^3 := by
    refine (Nat.cast_le.mpr hjet).trans (hJ.2.trans ?_)
    change 2 * (m : ℝ) * R^40 ≤ (m : ℝ)^3
    linarith only [mul_le_mul_of_nonneg_left hR40 (by positivity : 0 ≤ 2*(m : ℝ)),
      mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ m by linarith) (sq_nonneg (m : ℝ))]
  have hcore := passiveCap hm1 hr' hR (hf.trans hz) ((div_le_iff₀ hl2).mp hβ) hpass
  have hW : (Fintype.card (W × (Fin k → Fin N)) : ℝ) ≤ (2 : ℝ)^((m : ℝ)^3) := by
    refine le_trans ?_ hcore
    have j₀ : JetIndex (fullᶜ).card J := ⟨fun _ => 0, by simpa [jetDegree] using hj0⟩
    exact_mod_cast Fintype.card_le_of_injective
      (fun w : W × (Fin k → Fin N) => (j₀,w)) (fun _ _ h => congrArg Prod.snd h)
  have hsq : (m : ℝ) ≤ (m : ℝ)^2 := le_self_pow₀ hm1 (by decide)
  have hz2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (hz.trans hsq)
  have hcap (e : ℕ) (he : e ≤ 8) : (2 : ℝ)^((m : ℝ)^e) ≤ b := by
    rw [← Nat.cast_pow, Real.rpow_natCast]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (Nat.pow_le_pow_right (by omega : 0 < m) he)
  refine ⟨?_,?_,hcore.trans (hcap 3 (by decide)),?_⟩
  · intro ξ L hξ j l
    refine (hleft ξ L hξ j l).trans (le_trans ?_ (hcap 2 (by decide)))
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ R^z)).trans hwide
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Nat.cast_mul, Nat.cast_pow]
    simp only [precision, mul_zero, Real.rpow_zero, mul_one] at hc
    exact (rightCap hm' (hf.trans hz) hj (by positivity) (by positivity) (by positivity)
      (by positivity) hp (hD.trans hz2) hW (hg.trans hz2) (hκ.trans hz2)
      (hn.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hc))
      (hP.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hz₁.trans hsq)))).trans
        (hcap 8 le_rfl)
  · unfold b Y
    rw [← pow_mul, show (10 : ℕ) = 8 + 2 by decide, pow_add]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (Nat.mul_le_mul_left _ (hm.trans (by exact_mod_cast hsq : m ≤ m^2)))

end Q484.TraceNext
