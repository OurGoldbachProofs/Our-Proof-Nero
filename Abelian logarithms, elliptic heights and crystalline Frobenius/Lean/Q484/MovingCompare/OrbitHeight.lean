import Q484.MovingCompare.WordSize
namespace Q484.MovingCompare
open Q484.Smooth

def WordSize.enlarge {K X Ξ : Type} [Field K] [NumberField K] [Fintype X] [DecidableEq X]
    {n l : ℕ} {x W B W' : ℝ} {Z : Ξ → Matrix X X K}
    {digits : Fin (n*l) × Bool → ℤ → List Ξ} (v : WordSize x Z digits W B) (h : W ≤ W') :
    WordSize x Z digits W' B :=
  { v with hJlog := v.hJlog.trans (mul_le_mul_of_nonneg_right h (Real.log_pos (by norm_num)).le) }

theorem orbit_height {u n bits : ℕ} {W R precision : ℝ}
    (hu : 1 ≤ (u:ℝ)) (hu' : (u:ℝ) ≤ W) (hn : n+1 ≤ u) (hb : (bits:ℝ) ≤ 16*W)
    (hr : 128*(u:ℝ) ≤ R) (hp : 0 ≤ precision) :
    W ≤ W*R ∧
    ((u+u*(n+1)+(bits+2)*2+(bits*2+5)*n+1 : ℕ) : ℝ) ≤ W*R ∧
    precision ≤ (⌈precision⌉₊:ℝ) ∧ (2:ℝ)^(precision/3) ≤ 2^⌈precision⌉₊ ∧
    (⌈precision⌉₊:ℝ) ≤ (W*R+precision+1)*(u:ℝ)^2 := by
  have hw := hu.trans hu'
  have hr' : 1 ≤ R := by linarith
  have hwu := le_mul_of_one_le_right (zero_le_one.trans hw) hu
  have hwr := le_mul_of_one_le_right (zero_le_one.trans hw) hr'
  have hnu : (n:ℝ) + 1 ≤ u := by exact_mod_cast hn
  have h₀ := Nat.le_ceil precision
  refine ⟨hwr,?_,h₀,?_,?_⟩
  · push_cast
    have h₁ := mul_le_mul hu' hnu (by positivity) (zero_le_one.trans hw)
    have h₂ := mul_le_mul (show (bits:ℝ)*2+5 ≤ 37*W by linarith)
      (show (n:ℝ) ≤ u by linarith) (by positivity) (by positivity)
    have h₃ := mul_le_mul_of_nonneg_left hr (zero_le_one.trans hw)
    linarith only [h₁,h₂,h₃,hwu,hu',hb,hw]
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · refine (Nat.ceil_lt_add_one hp).le.trans ?_
    exact (by linarith : precision+1 ≤ W*R+precision+1).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hu))

end Q484.MovingCompare
