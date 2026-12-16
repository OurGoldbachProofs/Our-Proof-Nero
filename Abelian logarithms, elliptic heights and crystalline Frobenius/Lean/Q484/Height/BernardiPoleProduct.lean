import Mathlib
namespace Q484.Height

theorem bernardi_pole_product {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))
    (X Y b₂ b₄ b₆ b₈ : K) (hx : v X < 0) (hy : v Y < 0)
    (h₂ : 0 ≤ v b₂) (h₄ : 0 ≤ v b₄) (h₆ : 0 ≤ v b₆) (h₈ : 0 ≤ v b₈) :
    v (X^2*Y^2-b₄*X*Y-b₆*(X+Y)-b₈) = (2:ℕ) • v X + (2:ℕ) • v Y ∧
    (2:ℕ) • v X + (2:ℕ) • v Y ≤ v (2*X*Y*(X+Y)+b₂*X*Y+b₄*(X+Y)+b₆) ∧
    (2:ℕ) • v X + (2:ℕ) • v Y ≤ v ((X-Y)^2) := by
  have hxy : v X + v Y ≤ v X := add_le_of_nonpos_right hy.le
  have hyx : v X + v Y ≤ v Y := add_le_of_nonpos_left hx.le
  have hsum := v.map_le_add hxy hyx
  have hdiff := v.map_le_sub hxy hyx
  have hlt : (v X + v Y) + (v X + v Y) < v X + v Y := by
    obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt (hxy.trans_lt hx))
    have hn := hxy.trans_lt hx
    rw [← ha] at hn ⊢
    norm_cast at hn ⊢
    omega
  have hc (c : K) (h : 0 ≤ v c) : v X + v Y ≤ v (c*X*Y) := by
    rw [v.map_mul,v.map_mul,add_assoc]
    exact le_add_of_nonneg_left h
  have hs (c : K) (h : 0 ≤ v c) : v X + v Y ≤ v (c*(X+Y)) := by
    rw [v.map_mul]
    exact hsum.trans (le_add_of_nonneg_left h)
  have hn := hlt.trans (hxy.trans_lt hx)
  rw [two_smul,two_smul,add_add_add_comm (v X) (v X) (v Y) (v Y)]
  constructor
  · have h0 : v (X^2*Y^2) = (v X+v Y)+(v X+v Y) := by
      rw [← mul_pow, sq, v.map_mul, v.map_mul]
    have ha := v.map_sub_eq_of_lt_left (show v (X^2*Y^2) < v (b₄*X*Y) by
      rw [h0]; exact hlt.trans_le (hc _ h₄))
    have hb := v.map_sub_eq_of_lt_left (show v (X^2*Y^2-b₄*X*Y) < v (b₆*(X+Y)) by
      rw [ha,h0]; exact hlt.trans_le (hs _ h₆))
    have hd := v.map_sub_eq_of_lt_left (show v (X^2*Y^2-b₄*X*Y-b₆*(X+Y)) < v b₈ by
      rw [hb,ha,h0]; exact hn.trans_le h₈)
    rw [hd,hb,ha,h0]
  constructor
  · have htwo : 0 ≤ v (2 : K) := by
      rw [← one_add_one_eq_two]
      exact v.map_le_add v.map_one.ge v.map_one.ge
    apply v.map_le_add _ (hn.le.trans h₆)
    apply v.map_le_add _ (hlt.le.trans (hs _ h₄))
    apply v.map_le_add _ (hlt.le.trans (hc _ h₂))
    rw [v.map_mul]
    exact add_le_add (hc _ htwo) hsum
  · rw [sq,v.map_mul]
    exact add_le_add hdiff hdiff

end Q484.Height

