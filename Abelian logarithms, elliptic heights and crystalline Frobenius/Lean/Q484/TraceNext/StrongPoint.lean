import Q484.ExtensionsFull.PointScales
import Q484.ExtensionsFull.PointLoss

namespace Q484.TraceNext
open Q484.Scales Q484.ExtensionsFull Filter

/-- Include the Frobenius conversion factor in the uniform point estimate. -/
theorem strongPointTransfer {m D : ℕ → ℕ} (h : PaperScale m D) (k : ℕ)
    {a E : ℝ} (ha : 0 < a) (hE : 0 ≤ E) (target : ℝ) :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let R := smoothR (m i)
      let P := precision a (m i) (D i)
      let T := max E target + 2
      let X := (2:ℝ)^(P*R^E)
      let tol := (2:ℝ)^(-3*P*R^T)
      ∀ α : ℝ, 0 ≤ α → α ≤ tol + tol →
        X^(40*U+1)*α ≤ (2:ℝ)^(-(P*R^target)) := by
  filter_upwards [pointScales h k a E target,
    h.m_top.eventually (eventually_ge_atTop 1),
    h.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1)] with i run hm hd hr
  intro U R P T X tol α hα hbound
  have hp : 1 ≤ P := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hm : (1:ℝ) ≤ m i)
    (Real.one_le_rpow (by exact_mod_cast hd : (1:ℝ) ≤ D i) (by positivity : 0 ≤ 2*a))
  have hp0 : 0 ≤ P := zero_le_one.trans hp
  have hr1 : 1 ≤ R := hr
  have ht : E ≤ T := by unfold T; linarith [le_max_left E target]
  have he := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 ht) hp0
  have hw : 1 ≤ P*R^T := one_le_mul_of_one_le_of_one_le hp (Real.one_le_rpow hr1 (hE.trans ht))
  have hx : 0 ≤ X := by unfold X; positivity
  rw [pow_succ, mul_assoc]
  refine (run.2.2 (X*α) (mul_nonneg hx hα) ?_).2
  refine (mul_le_mul_of_nonneg_left hbound hx).trans ?_
  change X * (tol + tol) ≤ (2:ℝ)^(-(P*R^T))
  rw [← two_mul]
  unfold tol X
  have h2 : (0:ℝ) < 2 := by norm_num
  conv_lhs => rhs; lhs; rw [← Real.rpow_one (2:ℝ)]
  rw [← Real.rpow_add h2, ← Real.rpow_add h2]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [he, hw])

theorem strongPointLoss {m D : ℕ → ℕ} (h : PaperScale m D) (k : ℕ)
    {a E : ℝ} (ha : 0 < a) (hE : 0 ≤ E) (target : ℝ) :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let R := smoothR (m i)
      let P := precision a (m i) (D i)
      let T := max E target + 2
      let X := (2:ℝ)^(P*R^E)
      let tol := (2:ℝ)^(-3*P*R^T)
      ∀ (dim steps entries : ℕ) (B δ α : ℝ),
        4 ≤ X → 1 ≤ U → (dim : ℝ) ≤ X → steps ≤ U → ((steps+1 : ℕ) : ℝ) ≤ X →
        (entries : ℝ) ≤ X → 0 ≤ B → B ≤ X^12 → 0 ≤ δ → δ ≤ X^(4*U)*α →
        0 ≤ α → α ≤ tol + tol →
        (entries : ℝ) * ((dim : ℝ) * B *
          ((dim : ℝ)^steps * ((steps+1 : ℕ) : ℝ) * B^steps) * δ) ≤
            (2:ℝ)^(-(P*R^target)) := by
  filter_upwards [strongPointTransfer h k ha hE target] with i run
  intro U R P T X tol dim steps entries B δ α hx hu hd hs hsx he hb hB hδ hcost hα herr
  have hw := pointLoss hx hu hd hs hsx hb hB hδ hcost hα
  refine (mul_le_mul he hw (by positivity) (by linarith : 0 ≤ X)).trans ?_
  rw [← mul_assoc, ← pow_succ']
  exact run α hα herr

end Q484.TraceNext
