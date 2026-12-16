import Mathlib
namespace Q484.Height

variable {K : Type*} [Field K]

theorem bernardi_slope (W : WeierstrassCurve.Affine K) (v : AddValuation K (WithTop ℤ))
    (x u y w : K) (h : x ≠ u) (hx : 0 ≤ v x) (hu : 0 ≤ v u)
    (ha₁ : 0 ≤ v W.a₁) (ha₂ : 0 ≤ v W.a₂) :
    min 0 (v (W.addX x u ((y-w)/(x-u)))) + (v (x-u) + v (x-u)) =
      min (v (x-u)) (v (y-w)) + min (v (x-u)) (v (y-w)) := by
  let s := (y-w)/(x-u)
  have he : v (y-w) = v s + v (x-u) := by
    rw [← v.map_mul, show s * (x-u) = y-w from div_mul_cancel₀ _ (sub_ne_zero.mpr h)]
  have hm : min (v (x-u)) (v (y-w)) = min 0 (v s) + v (x-u) := by
    rw [he, ← min_add_add_right, zero_add]
  have hl : min 0 (v (W.addX x u s)) = min 0 (v s) + min 0 (v s) := by
    unfold WeierstrassCurve.Affine.addX
    rcases le_or_gt 0 (v s) with hs | hs
    · have h1 : 0 ≤ v (s^2) := by rw [sq, v.map_mul]; exact add_nonneg hs hs
      have h2 : 0 ≤ v (W.a₁ * s) := by rw [v.map_mul]; exact add_nonneg ha₁ hs
      rw [min_eq_left (v.map_le_sub (v.map_le_sub (v.map_le_sub
        (v.map_le_add h1 h2) ha₂) hx) hu), min_eq_left hs, zero_add]
    · have hlt : v s + v s < v s := by
        obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hs)
        rw [← ha] at hs ⊢
        norm_cast at hs ⊢
        omega
      have hsq : v (s^2) = v s + v s := by rw [sq, v.map_mul]
      have hc : v (s^2) < v (W.a₁*s) := by
        rw [hsq, v.map_mul]
        exact hlt.trans_le (le_add_of_nonneg_left ha₁)
      have h1 := v.map_add_eq_of_lt_left hc
      have hn := hlt.trans hs
      have h2 := v.map_sub_eq_of_lt_left (show v (s^2+W.a₁*s) < v W.a₂ by
        rw [h1, hsq]; exact hn.trans_le ha₂)
      have h3 := v.map_sub_eq_of_lt_left (show v (s^2+W.a₁*s-W.a₂) < v x by
        rw [h2, h1, hsq]; exact hn.trans_le hx)
      have h4 := v.map_sub_eq_of_lt_left (show v (s^2+W.a₁*s-W.a₂-x) < v u by
        rw [h3, h2, h1, hsq]; exact hn.trans_le hu)
      rw [h4, h3, h2, h1, hsq, min_eq_right hn.le, min_eq_right hs.le]
  rw [hm, hl]
  ac_rfl

end Q484.Height


