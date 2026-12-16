import Q484.Local.DiscIndices
open Q484.Local
namespace Q484.Readout
set_option maxHeartbeats 700000

private theorem nodeMassDyadic (b L J : ℕ) (T : ℝ)
    (h : (b:ℝ) * (L:ℝ) + T ≤ J) :
    ((2:ℝ)^b)^L * (2:ℝ)^T ≤ (2:ℝ)^J := by
  rw [← pow_mul, ← Real.rpow_natCast, Nat.cast_mul,
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2), ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

private theorem nodeMassPowers (W y : ℝ) (n a A E : ℕ) :
    (W^3)^n * ((W^a)^A * ((W^3)^A * y)) * W^E =
      W^(3*n + a*A + 3*A + E) * y := by
  rw [pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul]
  ac_rfl

theorem nodeMassAux (n s d a A Q : ℕ) {B M x R T : ℝ}
    (hcount : (discIndices n A).card ≤ (A+1)^n) (hB : 0 ≤ B) (hx : 4 ≤ x) (hr : 1 ≤ R) (ht : 1 ≤ T)
    (hw : x ≤ (2:ℝ)^⌈R^2⌉₊) (hc : 1 + n * ((s:ℝ) * B * (1+d)) ≤ x)
    (hk : 2 * (3*(n:ℝ) + a + 5 + d) + 1 ≤ R)
    (hs : T ≤ x^2) (hA : (A:ℝ) ≤ T) (hQ : (Q:ℝ) ≤ T)
    (hM : 0 ≤ M) (hm : M ≤ (2:ℝ)^T) :
    let W := (2:ℝ)^⌈R^2⌉₊
    ((discIndices n A).card : ℝ) * ((x^a)^A *
      ((1 + (n:ℝ) * ((s:ℝ) * B * ((Q:ℝ) + d)))^A * M)) *
        W^(A + (Q + A*d)) ≤ (2:ℝ)^⌈T * R^6⌉₊ := by
  intro W
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one ht
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hr
  have hW0 : 0 < W := by unfold W; positivity
  have hx0 : 0 ≤ x := by linarith
  have hw1 : 1 ≤ W := (by linarith : 1 ≤ x).trans hw
  have hw2 : 1 ≤ W^2 := one_le_pow₀ hw1
  have htw : T ≤ W^2 := hs.trans (pow_le_pow_left₀ hx0 hw 2)
  have ha : (A:ℝ)+1 ≤ W^3 := by
    calc
      _ ≤ W^2 + W^2 := add_le_add (hA.trans htw) hw2
      _ = 2 * W^2 := by ring
      _ ≤ W * W^2 := mul_le_mul_of_nonneg_right ((by linarith : 2 ≤ x).trans hw) (by positivity)
      _ = _ := by ring
  have hcard : ((discIndices n A).card : ℝ) ≤ (W^3)^n := by
    have h : ((discIndices n A).card : ℝ) ≤ ((A:ℝ)+1)^n := by exact_mod_cast hcount
    exact h.trans (pow_le_pow_left₀ (by positivity) ha _)
  have hq : (Q:ℝ) + d ≤ (1 + (d:ℝ)) * W^2 := by
    rw [add_mul, one_mul]
    exact add_le_add (hQ.trans htw) (le_mul_of_one_le_right (by positivity) hw2)
  have hbase : 1 + (n:ℝ) * ((s:ℝ) * B * ((Q:ℝ)+d)) ≤ W^3 := by
    calc
      _ ≤ W^2 + (n:ℝ) * ((s:ℝ) * B * ((1 + (d:ℝ))*W^2)) :=
        add_le_add hw2 (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hq (by positivity)) (by positivity))
      _ = (1 + n * ((s:ℝ) * B * (1+d))) * W^2 := by ring
      _ ≤ W * W^2 := mul_le_mul_of_nonneg_right (hc.trans hw) (sq_nonneg _)
      _ = _ := by ring
  let L := 3*n + a*A + 3*A + (A + (Q + A*d))
  have hl : (L:ℝ) ≤ (3*(n:ℝ)+a+5+d)*T := by
    unfold L
    push_cast
    linarith only [hA, hQ, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg (α := ℝ) a),
      mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg (α := ℝ) d)]
  have hc2 : (⌈R^2⌉₊:ℝ) ≤ 2*R^2 := by
    have h := Nat.ceil_lt_add_one (sq_nonneg R)
    linarith only [h, one_le_pow₀ hr (n := 2)]
  have he : (⌈R^2⌉₊:ℝ) * (L:ℝ) + T ≤ T * R^6 := by
    calc
      _ ≤ 2*R^2 * ((3*(n:ℝ)+a+5+d)*T) + T*R^2 :=
        add_le_add (mul_le_mul hc2 hl (by positivity) (by positivity))
          (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hr))
      _ = (2 * (3*(n:ℝ)+a+5+d)+1) * (T*R^2) := by ring
      _ ≤ R^4 * (T*R^2) := mul_le_mul_of_nonneg_right
        (hk.trans (by simpa using pow_le_pow_right₀ hr (by decide : (1:ℕ) ≤ 4))) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ (W^3)^n * ((W^a)^A * ((W^3)^A * (2:ℝ)^T)) * W^(A + (Q + A*d)) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul hcard
        (mul_le_mul (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hx0 hw a) A)
          (mul_le_mul (pow_le_pow_left₀ (by positivity) hbase A) hm
            hM (by positivity)) (by positivity) (by positivity))
        (by positivity) (by positivity)) (by positivity)
    _ = W^L * (2:ℝ)^T := nodeMassPowers W _ n a A _
    _ ≤ _ := nodeMassDyadic ⌈R^2⌉₊ L ⌈T*R^6⌉₊ T (he.trans (Nat.le_ceil _))

end Q484.Readout

