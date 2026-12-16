import Q484.ExtensionsFull.PointScales
import Q484.ExtensionsFull.PointLoss

namespace Q484.TraceNext
open Q484.Scales Q484.ExtensionsFull Filter

/-- In the ordinary case the cost of the original bases is measured at m,
while the available precision is measured at m D^(2a). An extra factor
of X covers the number of entries when estimating the Frobenius norm. -/
theorem ordinaryTransfer {M D : ℕ → ℕ} (h : PaperScale M D) (k : ℕ)
    (a E : ℝ) (ha : 0 < a) :
    ∀ᶠ j in atTop,
      let m := M j
      let U := auxU k m
      let R := smoothR m
      let P := precision a m (D j)
      let X := (2 : ℝ)^((m : ℝ) * R^E)
      X^(40*U+1) ≤ (2 : ℝ)^(P/2) ∧
      ∀ α : ℝ, 0 ≤ α → α ≤ (2 : ℝ)^(-2*P) + (2 : ℝ)^(-2*P) →
        X^(40*U+1)*α ≤ (2 : ℝ)^(-P) := by
  have ha' : 0 < 2*a := by positivity
  filter_upwards [h.absorb k 160 1 E ha', h.absorb k 4 0 E ha',
    h.m_top.eventually (eventually_ge_atTop 2), h.threshold ha' 1] with j hU hR hm hD
  intro m U R P X
  simp only [Real.rpow_one] at hU
  simp only [Real.rpow_zero, mul_one] at hR
  have hp : 2 ≤ P := (show (2 : ℝ) ≤ m by exact_mod_cast hm).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hD)
  have hX : X^(40*U+1) ≤ (2 : ℝ)^(P/2) := by
    unfold X
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    change 160 * (U : ℝ) * R^E ≤ (D j : ℝ)^(2*a) at hU
    change 4 * R^E ≤ (D j : ℝ)^(2*a) at hR
    unfold P precision
    linarith only [mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg (α := ℝ) m),
      mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α := ℝ) m)]
  refine ⟨hX,?_⟩
  intro α hα he
  rw [← mul_two] at he
  refine (mul_le_mul hX he hα (by positivity)).trans ?_
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [← mul_assoc, ← Real.rpow_add h2]
  conv_lhs => rhs; rw [← Real.rpow_one (2 : ℝ)]
  rw [← Real.rpow_add h2]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem ordinaryScales {M D : ℕ → ℕ} (h : PaperScale M D) (k : ℕ)
    (a E : ℝ) (ha : 0 < a) :
    ∀ᶠ j in atTop,
      let m := M j
      let U := auxU k m
      let R := smoothR m
      let P := precision a m (D j)
      let X := (2 : ℝ)^((m : ℝ) * R^E)
      let Y := (2 : ℝ)^(m^10)
      X^(40*U) ≤ Y ∧ Y^10 ≤ (2 : ℝ)^(m^11) ∧
      ∀ α : ℝ, 0 ≤ α → α ≤ (2 : ℝ)^(-2*P) + (2 : ℝ)^(-2*P) →
        X^(4*U)*α ≤ 1 ∧ X^(40*U)*α ≤ (2 : ℝ)^(-P) := by
  filter_upwards [ordinaryTransfer h k a E ha, pointScales h k 0 E 0] with j ht hs
  intro m U R P X Y
  have hr : 0 < R := smoothR_pos _
  have hx : 1 ≤ X := Real.one_le_rpow (by norm_num) (by positivity)
  have hp : 0 ≤ P := by unfold P precision; positivity
  refine ⟨?_,hs.2.1,?_⟩
  · simpa only [precision, mul_zero, Real.rpow_zero, mul_one] using hs.1
  intro α hα he
  have hb : X^(40*U)*α ≤ (2 : ℝ)^(-P) :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx (Nat.le_succ (40*U))) hα).trans
      (ht.2 α hα he)
  exact ⟨(mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx
    (show 4*U ≤ 40*U by omega)) hα).trans (hb.trans
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr hp))),hb⟩

theorem ordinaryPointLoss {M D : ℕ → ℕ} (h : PaperScale M D) (k : ℕ)
    (a E : ℝ) (ha : 0 < a) :
    ∀ᶠ j in atTop,
      let m := M j
      let U := auxU k m
      let P := precision a m (D j)
      let X := (2 : ℝ)^((m : ℝ) * smoothR m ^ E)
      ∀ (dim steps entries : ℕ) (B δ α : ℝ),
        4 ≤ X → 1 ≤ U → (dim : ℝ) ≤ X → steps ≤ U → ((steps+1 : ℕ) : ℝ) ≤ X →
        (entries : ℝ) ≤ X → 0 ≤ B → B ≤ X^12 → 0 ≤ δ → δ ≤ X^(4*U)*α →
        0 ≤ α → α ≤ (2 : ℝ)^(-2*P) + (2 : ℝ)^(-2*P) →
        (entries : ℝ) * ((dim : ℝ) * B *
          ((dim : ℝ)^steps * ((steps+1 : ℕ) : ℝ) * B^steps) * δ) ≤ (2 : ℝ)^(-P) := by
  filter_upwards [ordinaryTransfer h k a E ha] with j ht
  intro m U P X dim steps entries B δ α hx hu hd hs hsx he hb hB hδ hcost hα herr
  have hw := pointLoss hx hu hd hs hsx hb hB hδ hcost hα
  refine (mul_le_mul he hw (by positivity) (by linarith : 0 ≤ X)).trans ?_
  rw [← mul_assoc, ← pow_succ']
  exact ht.2 α hα herr

end Q484.TraceNext
