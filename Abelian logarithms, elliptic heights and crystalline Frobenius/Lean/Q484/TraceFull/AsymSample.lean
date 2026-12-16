import Q484.Main.WordFieldSize

namespace Q484.TraceFull
open Q484.Scales Filter NumberField
open scoped NumberField

/-- The width parameter s here counts the full word length (m*s in Final). -/
theorem sampleEntryCard {s d u : ℕ} (hd : 0 < d)
    (h : (s : ℝ) + Real.logb 2 d ≤ (u : ℝ) / 2) :
    Fintype.card ((Fin 3 → Fin s → Fin 2) × (Fin 2 → Fin d)) ≤ 2 ^ (3 * u) := by
  have ld : 0 ≤ Real.logb 2 d := by
    rw [Real.logb]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ d from hd)))
      (Real.log_nonneg (by norm_num))
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  suffices hs : ((2 : ℝ) ^ s) ^ 3 * (d : ℝ) ^ 2 ≤ (2 : ℝ) ^ (3 * u : ℕ) by
    exact_mod_cast hs
  have h1 : (d:ℝ) ≤ (2:ℝ)^Real.logb 2 d :=
    (Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num) (by positivity : 0 < (d:ℝ))).symm.le
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 2)
    (by positivity : 0 ≤ ((2:ℝ)^s)^3)).trans ?_
  rw [← Real.rpow_natCast (2:ℝ) s, ← Real.rpow_natCast _ 3, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2), ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) u]

private theorem logPad {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ≤ (2 : ℝ)^y) : Real.logb 2 (2 + x) ≤ 2 + y := by
  apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) (by positivity)).mpr
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_two]
  linarith [Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hy]

private theorem logOne {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ≤ (2 : ℝ)^y) : Real.logb 2 (1 + x) ≤ 2 + y := by
  apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) (by positivity)).mpr
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_two]
  linarith [Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hy]

private theorem sqrtCard {d : ℕ} {y : ℝ} (h : (d:ℝ) ≤ (2:ℝ)^y) :
    Real.sqrt d ≤ (2:ℝ)^y := by
  rcases Nat.eq_zero_or_pos d with hd|hd
  · simp only [hd,Nat.cast_zero,Real.sqrt_zero]
    positivity
  have h1 : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d from hd)
  exact (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩ : Real.sqrt d ≤ (d:ℝ)).trans h

set_option maxHeartbeats 1000000 in
private theorem logSample {U V : Type} [Fintype U] [Fintype V]
    {u t d : ℕ} {H W R : ℝ} (hW : 1 ≤ W) (hR : 1 ≤ R)
    (hu : (u:ℝ) ≤ W) (ht : (t:ℝ) ≤ R) (hh : H ≤ W)
    (hd : d ≤ 2^u) (hc : Fintype.card (U × V) ≤ 2^(3*u)) :
    Real.logb 2 (1 + (d:ℝ)) +
      Real.logb 2 (1 + Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V)))) +
      (t : ℝ) * Real.logb 2 (2 + Real.sqrt (Fintype.card (U × V)) * (2 : ℝ)^H) ≤
        16 * (W * R) := by
  have h1 := logOne (Nat.cast_nonneg d) (Nat.cast_nonneg u)
    (by rw [Real.rpow_natCast]; exact_mod_cast hd)
  have hdim : (Fintype.card ((Fin t → U) × (Fin t → V)):ℝ) ≤
      (2:ℝ)^(((3*u*t : ℕ):ℝ)) := by
    rw [Real.rpow_natCast]
    have h := Nat.pow_le_pow_left hc t
    rw [Fintype.card_prod, mul_pow, ← pow_mul] at h
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    exact_mod_cast h
  have h2 := logOne (Real.sqrt_nonneg _) (Nat.cast_nonneg (3*u*t)) (sqrtCard hdim)
  have h3 : Real.sqrt (Fintype.card (U × V)) * (2:ℝ)^H ≤
      (2:ℝ)^(((3*u:ℕ):ℝ) + W) := by
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul (sqrtCard (by rw [Real.rpow_natCast]; exact_mod_cast hc))
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hh) (by positivity) (by positivity)
  have h4 := mul_le_mul_of_nonneg_left (logPad (by positivity) (by positivity) h3)
    (Nat.cast_nonneg (α := ℝ) t)
  have hwr := le_mul_of_one_le_right (by linarith : 0 ≤ W) hR
  have htr := mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ W)
  have hut := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) t)
  push_cast at h2 h4
  linarith only [h1,h2,h4,hwr,htr,hut,hW,hu,ht,le_mul_of_one_le_left
    (by linarith : 0 ≤ R) hW]

private theorem powerU {m D : ℕ → ℕ} (h : PaperScale m D) (k j : ℕ) :
    ∀ᶠ n in atTop, (auxU k (m n) : ℝ)^j ≤ smoothR (m n) := by
  filter_upwards [(h.U_R k j one_pos).bound one_pos] with n hn
  change ‖(auxU k (m n):ℝ)^(j:ℝ)‖ ≤ 1 * ‖smoothR (m n)^(1:ℝ)‖ at hn
  simpa only [Real.rpow_natCast,Real.rpow_one,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α:=ℝ) (auxU k (m n))) j),
    abs_of_pos (smoothR_pos _),one_mul] using hn

set_option maxHeartbeats 2500000 in
/-- Section 3.5. One exponent works for every later level, field, sample
family and model precision. The uniform field growth is the hypothesis
of the arithmetic trace proposition. -/
theorem asymSample {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k)
    (e : ℕ) (B E A : ℝ) (hE : 0 ≤ E) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ n in atTop, ∀ (U V L : Type) [Fintype U] [Fintype V] [Fintype L]
      (F : Type) [Field F] [NumberField F] (places : Finset (Ideal (𝓞 F)))
      (q t : ℕ) (P H : ℝ),
      (m n:ℝ) ≤ P → (q:ℝ) ≤ P → t ≤ (auxU k (m n))^100 →
      H ≤ P * smoothR (m n)^E →
      (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ B*(m n:ℝ)^e →
      Fintype.card (U × V) ≤ 2^(3*auxU k (m n)) → places.card ≤ Module.finrank ℚ F →
      (Fintype.card L:ℝ) ≤ (2:ℝ)^(A*(auxU k (m n):ℝ)) →
      Real.logb 2 (Module.finrank ℚ F : ℝ) +
        Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
        q + t * H ≤ P * smoothR (m n) ^ (β - 1) ∧
      Real.logb 2 (1 + (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ)) +
        Real.logb 2 (1 + Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V)))) +
        (t : ℝ) * Real.logb 2 (2 + Real.sqrt (Fintype.card (U × V)) * (2 : ℝ)^H) ≤
        P * smoothR (m n) ^ (β - 1) ∧
      ∃ a : ℝ, (places.card : ℝ) * Fintype.card L ≤ (2 : ℝ) ^ a ∧
        a + 1 + (auxU k (m n):ℝ) ^ 390 ≤ P * smoothR (m n) ^ β / 2 := by
  refine ⟨E + 4, by linarith, ?_⟩
  have hm := ((h.R_D 1 one_pos).trans (h.D_m 1 one_pos)).bound one_pos
  filter_upwards [Q484.Main.word_field_size h hk e B, h.m_top.eventually (grid_size hk (e+1)),
    powerU h k 1,powerU h k 100,powerU h k 390,hm,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop (max 16 A))] with
    n hfield hgrid hu ht hu' hm' hr
  intro U V L _ _ _ F _ _ places q t P H hp hq ht' hh hf hc hv hl
  obtain ⟨hd,hlog⟩ := hfield F hf
  let R := smoothR (m n)
  let W := P * R^E
  change max 16 A ≤ R at hr
  have hr16 : 16 ≤ R := (le_max_left _ _).trans hr
  have hr1 : 1 ≤ R := by linarith
  have hr0 : 0 < R := by linarith
  have hrm : R ≤ (m n:ℝ) := by
    change ‖R^(1:ℝ)‖ ≤ 1 * ‖(m n:ℝ)^(1:ℝ)‖ at hm'
    simpa only [Real.rpow_one,Real.norm_eq_abs,abs_of_pos hr0,Nat.abs_cast,one_mul] using hm'
  have hP : R ≤ P := hrm.trans hp
  have hpW : P ≤ W := le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hr1 hE)
  have hRW := hP.trans hpW
  have hw1 := hr1.trans hRW
  have hwR := le_mul_of_one_le_right (by linarith : 0 ≤ W) hr1
  have hlower : 16 * (W * R) ≤ P * R^(E + 4 - 1) := by
    have hsq : 16 ≤ R^2 := hr16.trans (le_self_pow₀ hr1 (by decide : (2:ℕ) ≠ 0))
    refine (mul_le_mul_of_nonneg_right hsq (by linarith only [hwR,hw1] : 0 ≤ W * R)).trans ?_
    rw [show E + 4 - 1 = E + ((3:ℕ):ℝ) by norm_num; ring, Real.rpow_add hr0,
      Real.rpow_natCast]
    unfold W
    exact le_of_eq (by ring)
  have huR : (auxU k (m n):ℝ) ≤ R := by simpa only [pow_one] using hu
  have htR : (t:ℝ) ≤ R := le_trans (by exact_mod_cast ht') ht
  have hd' := hd.trans hgrid
  refine ⟨le_trans ?_ hlower, le_trans ?_ hlower,
    (auxU k (m n):ℝ) + A * (auxU k (m n):ℝ), ?_, ?_⟩
  · have hth := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) t)
    have htw := mul_le_mul_of_nonneg_right htR (by linarith : 0 ≤ W)
    change (t:ℝ)*H ≤ t*W at hth
    linarith only [hlog,huR,hRW,hq,hpW,hwR,hth,htw,hw1]
  · rw [AlgHom.card]
    exact logSample hw1 hr1 (huR.trans hRW) htR hh hd' hc
  · rw [Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_natCast]
    exact mul_le_mul (by exact_mod_cast hv.trans hd') hl (by positivity) (by positivity)
  · have hA := (le_max_right (16:ℝ) A).trans hr
    have ha := mul_le_mul hA (huR.trans hRW) (Nat.cast_nonneg _) hr0.le
    have hlarge := hlower.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hr1 (show E + 4 - 1 ≤ E + 4 by linarith))
      (by linarith : 0 ≤ P))
    change (auxU k (m n):ℝ)^390 ≤ R at hu'
    change _ ≤ P * R^(E + 4) / 2
    linarith only [ha,hlarge,hu',huR,hRW,hwR,hw1]

end Q484.TraceFull

