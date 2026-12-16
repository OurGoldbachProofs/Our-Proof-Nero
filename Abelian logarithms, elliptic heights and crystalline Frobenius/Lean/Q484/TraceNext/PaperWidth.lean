import Q484.TraceNext.PaperThreshold
import Q484.Upper.TowerJetBudget

namespace Q484.TraceNext
open Q484.Compression Q484.Scales Q484.Upper Filter
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem paperWidthPower {seq deg : ℕ → ℕ} (scale : PaperScale seq deg) (k : ℕ) :
    ∀ᶠ i in atTop, let β := Fin ⌈X (seq i)^3⌉₊
      ((Fintype.card β ^ Fintype.card (Fin k) : ℕ):ℝ) ≤ Real.sqrt (smoothR (seq i)) := by
  filter_upwards [nodeSelectionScale scale (Fin 1) k
    (by norm_num : (0:ℝ) < 1/2) zero_lt_one] with i h
  intro β
  have hf := Finset.card_le_univ (fullSelectionIndices (Fin k) (β × Fin 1))
  rw [card_fullSelectionIndices, Fintype.card_prod, Fintype.card_fin 1, mul_one] at hf
  rw [Real.sqrt_eq_rpow]
  exact (Nat.cast_le.mpr hf).trans h.1

theorem paperWidthCards {seq deg : ℕ → ℕ} (scale : PaperScale seq deg) (k d : ℕ) :
    ∀ᶠ i in atTop,
    let β := Fin ⌈X (seq i)^3⌉₊
    let P := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let F := collapsedFull P (Fin k → β)
    let x := smoothR (seq i)
    (F.card:ℝ) ≤ x ∧ ((Fᶜ).card:ℝ) ≤ x ∧
    (Fintype.card (Fin k × β):ℝ)*d ≤ x ∧
    (((Fᶜ).card * (Fintype.card β ^ Fintype.card (Fin k)) : ℕ):ℝ) ≤ x ∧
    (F.card:ℝ)*(1+(d^k:ℕ)) ≤ x := by
  filter_upwards [paperWidthPower scale k, paperWidthPower scale 1,
    nodeSelectionScale scale (Fin d) k (by norm_num : (0:ℝ) < 1/2) zero_lt_one,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop
      ((1+((d^k:ℕ):ℝ)+k*d)^2))] with i hf hb hs hx
  intro β P F x
  have he : (Fᶜ).card = Fintype.card P := by
    simp only [F, Finset.card_compl, Fintype.card_sum, collapsedFull,
      Finset.card_map, Finset.card_univ, Nat.add_sub_cancel]
  have hP : Fintype.card P ≤ Fintype.card ↥(allSelections (Fin k) (β × Fin d)) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hp : ((Fᶜ).card:ℝ) ≤ Real.sqrt x := by
    rw [he, Real.sqrt_eq_rpow]
    exact (Nat.cast_le.mpr hP).trans hs.1
  have hF : (F.card:ℝ) ≤ Real.sqrt x := by
    simp only [F, collapsedFull, Finset.card_map, Finset.card_univ, Fintype.card_fun]
    exact hf
  have hβ : (Fintype.card β:ℝ) ≤ Real.sqrt x := by
    simpa only [Fintype.card_fin 1, pow_one] using hb
  have hroot : 1+((d^k:ℕ):ℝ)+k*d ≤ Real.sqrt x :=
    Real.le_sqrt_of_sq_le hx
  have hx0 : 0 ≤ x := (smoothR_pos _).le
  have prod {a b : ℝ} (ha : a ≤ Real.sqrt x) (hb' : b ≤ Real.sqrt x)
      (h : 0 ≤ b) : a*b ≤ x :=
    (mul_le_mul ha hb' h (Real.sqrt_nonneg _)).trans (Real.mul_self_sqrt hx0).le
  have h1 : 1 ≤ Real.sqrt x := by
    linarith [Nat.cast_nonneg (α := ℝ) (d^k), show (0:ℝ) ≤ k*d by positivity]
  refine ⟨by simpa using prod hF h1 zero_le_one, by simpa using prod hp h1 zero_le_one,
    ?_, ?_, prod hF (by linarith [show (0:ℝ) ≤ k*d by positivity]) (by positivity)⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_comm (k:ℝ), mul_assoc]
    exact prod hβ (by linarith [Nat.cast_nonneg (α := ℝ) (d^k)]) (by positivity)
  · rw [Nat.cast_mul]
    exact prod hp hf (by positivity)

private theorem paperWidthSize (m n d f : ℕ) (hm : 0 < m)
    (hr : 3^18 ≤ smoothR m) (hn : (n:ℝ)*d ≤ smoothR m) (hf : (f:ℝ) ≤ smoothR m) :
    let x := smoothR m
    let J := ⌈(m:ℝ)*x^20⌉₊
    4*⌈2*x⌉₊^3*n*d*(J+f*(m-1)) ≤ jetOrder m := by
  intro x J
  have hx : 324 ≤ x := le_trans (by norm_num : (324:ℝ) ≤ 3^18) hr
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hJ : (J:ℝ) ≤ (m:ℝ)*x^20+1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ (m:ℝ)*x^20)).le
  have hx20 : x ≤ x^20 := by
    simpa only [pow_one] using pow_le_pow_right₀ hx1 (by decide : 1 ≤ 20)
  have hf' : (f:ℝ)*((m-1:ℕ):ℝ) ≤ x^20*m :=
    mul_le_mul (hf.trans hx20) (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity) (by positivity)
  have hJ' : (J:ℝ)+(f:ℝ)*((m-1:ℕ):ℝ) ≤ 3*((m:ℝ)*x^20) := by
    linarith only [hJ,hf',one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ hx1 (n:=20))]
  apply (Nat.cast_le (α := ℝ)).mp
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  rw [mul_assoc (4 * _ : ℝ) (n:ℝ) (d:ℝ)]
  calc
    _ ≤ 4*(3*x)^3*x*(3*((m:ℝ)*x^20)) := by
      have hc := localCeil_le_three x hx1
      gcongr
    _ = 324 * ((m:ℝ)*x^24) := by ring
    _ ≤ x * ((m:ℝ)*x^24) := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = (m:ℝ)*x^25 := by ring
    _ ≤ (m:ℝ)*x^40 := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hx1 (by decide : 25 ≤ 40)) (by positivity)
    _ ≤ _ := Nat.le_ceil _

theorem paperWidth {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) :
    ∀ᶠ i in atTop,
    let m := seq i
    let β := Fin ⌈X m^3⌉₊
    let P := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let F := collapsedFull P (Fin k → β)
    let R := ⌈2*smoothR m⌉₊
    let J := ⌈(m:ℝ)*smoothR m^20⌉₊
    2 ≤ R ∧ 0 < J ∧ 0 < (Fᶜ).card ∧
    R^18*((Fᶜ).card*(Fintype.card β ^ Fintype.card (Fin k)*m)) ≤ J ∧
    4*R^3*Fintype.card (Fin k × β)*d*(J+F.card*(m-1)) ≤ jetOrder m ∧
    ((2*R^3*F.card*(1+d^k):ℕ):ℝ) ≤ smoothR m^16 := by
  filter_upwards [paperWidthCards scale k d, towerJetBudget scale (by omega : 0 < k) hd,
    scale.m_top.eventually (eventually_gt_atTop 0),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (3^18))] with i cards jet hm hr
  intro m β P F R J
  obtain ⟨hf,_,hn,hs,hf'⟩ := cards
  obtain ⟨_,hR,hbudget,hsize,_⟩ :=
    paperThreshold m ((Fᶜ).card*(Fintype.card β ^ Fintype.card (Fin k))) F.card (d^k) hr hs hf'
  refine ⟨hR, Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr hm) (pow_pos (smoothR_pos m) 20)),
    ?_, ?_, paperWidthSize m _ d F.card hm hr hn hf, hsize⟩
  · have hp := jet.2.2.2.1
    simp only [Finset.card_compl] at hp ⊢
    exact hp
  rw [← mul_assoc (Fᶜ).card]
  exact hbudget

end Q484.TraceNext
