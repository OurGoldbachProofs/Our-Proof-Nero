import Q484.Height.BernardiSmoothProduct
import Q484.Height.BernardiMixedProduct
import Q484.Height.BernardiPoleProduct
import Q484.Height.BernardiSumProduct
import Q484.Height.BernardiGauss

namespace Q484.Height

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K) (v : AddValuation K (WithTop ℤ))

theorem bernardi_numerator_min (x u : K)
    (h₂ : 0 ≤ v W.b₂) (h₄ : 0 ≤ v W.b₄) (h₆ : 0 ≤ v W.b₆) (h₈ : 0 ≤ v W.b₈)
    (smooth : 0 ≤ v x → 0 ≤ v u → 0 < v (x-u) →
      v (bernardiSumNum W x u) = 0 ∨ v (bernardiProdNum W x u) = 0) :
    min (v ((x-u)^2)) (min (v (bernardiSumNum W x u)) (v (bernardiProdNum W x u))) =
      (2:ℕ) • min 0 (v x) + (2:ℕ) • min 0 (v u) := by
  rcases lt_or_ge (v x) 0 with hx|hx <;> rcases lt_or_ge (v u) 0 with hu|hu
  · obtain ⟨a,b,c⟩ := bernardi_pole_product v x u _ _ _ _ hx hu h₂ h₄ h₆ h₈
    unfold bernardiSumNum bernardiProdNum
    rw [a,min_eq_right b,min_eq_right c,min_eq_right hx.le,min_eq_right hu.le]
  · obtain ⟨a,b,c⟩ := bernardi_mixed_product v x u _ _ _ _ hx hu h₂ h₄ h₆ h₈
    unfold bernardiSumNum bernardiProdNum
    rw [c,min_eq_left (le_min b a),min_eq_right hx.le,min_eq_left hu,two_smul,two_smul,zero_add,add_zero]
  · obtain ⟨a,b,c⟩ := bernardi_mixed_product v u x _ _ _ _ hu hx h₂ h₄ h₆ h₈
    rw [bernardiSumNum_comm,bernardiProdNum_comm,sub_sq_comm x u,c]
    unfold bernardiSumNum bernardiProdNum
    rw [min_eq_left (le_min b a),min_eq_left hx,min_eq_right hu.le,two_smul,two_smul,zero_add,zero_add]
  · rw [min_eq_left hx,min_eq_left hu,smul_zero,zero_add]
    have mul {a b : K} (ha : 0 ≤ v a) (hb : 0 ≤ v b) : 0 ≤ v (a*b) := by
      rw [v.map_mul]; exact add_nonneg ha hb
    have two : 0 ≤ v (2 : K) := by
      rw [← one_add_one_eq_two]
      exact v.map_le_add (le_of_eq v.map_one.symm) (le_of_eq v.map_one.symm)
    have hs : 0 ≤ v (bernardiSumNum W x u) := by
      exact v.map_le_add (v.map_le_add (v.map_le_add (mul (mul (mul two hx) hu)
        (v.map_le_add hx hu)) (mul (mul h₂ hx) hu)) (mul h₄ (v.map_le_add hx hu))) h₆
    have ht : 0 ≤ v (bernardiProdNum W x u) := by
      unfold bernardiProdNum
      rw [sq,sq]
      exact v.map_le_sub (v.map_le_sub (v.map_le_sub (mul (mul hx hx) (mul hu hu))
        (mul (mul h₄ hx) hu)) (mul h₆ (v.map_le_add hx hu))) h₈
    have h := v.map_le_sub hx hu
    rw [sq,v.map_mul]
    apply le_antisymm _ (le_min (add_nonneg h h) (le_min hs ht))
    rcases h.eq_or_lt with he|hp
    · rw [← he,zero_add]; exact min_le_left _ _
    rcases smooth hx hu hp with e|e
    · rw [e]; exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [e]; exact (min_le_right _ _).trans (min_le_right _ _)

theorem bernardi_all_orders [DecidableEq K] {x y u w : K}
    (P : W.Equation x y) (Q : W.Equation u w) (hne : x ≠ u)
    (h₂ : 0 ≤ v W.b₂) (h₄ : 0 ≤ v W.b₄) (h₆ : 0 ≤ v W.b₆) (h₈ : 0 ≤ v W.b₈)
    (smooth : 0 ≤ v x → 0 ≤ v u → 0 < v (x-u) →
      v (bernardiSumNum W x u) = 0 ∨ v (bernardiProdNum W x u) = 0)
    {a b c d m : ℤ} (hm : v (x-u) = m)
    (hx : min 0 (v x) = ((-2*c : ℤ) : WithTop ℤ))
    (hu : min 0 (v u) = ((-2*d : ℤ) : WithTop ℤ))
    (ha : min 0 (v (W.addX x u (W.slope x u y w))) = ((-2*a : ℤ) : WithTop ℤ))
    (hb : min 0 (v (W.addX x u (W.slope x u y (W.negY u w)))) = ((-2*b : ℤ) : WithTop ℤ)) :
    m = a + b - (2*c + 2*d) := by
  have gauss := bernardi_gauss v (W.addX x u (W.slope x u y w))
    (W.addX x u (W.slope x u y (W.negY u w)))
  rw [bernardi_addX_sum W P Q hne,bernardi_addX_product W P Q hne,ha,hb] at gauss
  have eq := congrArg (fun t => t + v ((x-u)^2)) gauss
  have nz := pow_ne_zero 2 (sub_ne_zero.mpr hne)
  rw [← min_add_add_right,← min_add_add_right,zero_add,← v.map_mul,
    ← v.map_mul,div_mul_cancel₀ _ nz,div_mul_cancel₀ _ nz] at eq
  have h := bernardi_numerator_min W v x u h₂ h₄ h₆ h₈ smooth
  unfold bernardiSumNum bernardiProdNum at h
  rw [h,hx,hu,two_smul,two_smul,sq,v.map_mul,hm] at eq
  norm_cast at eq
  omega

end Q484.Height
