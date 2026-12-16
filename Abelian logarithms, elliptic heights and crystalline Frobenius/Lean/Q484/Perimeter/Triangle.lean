import Mathlib

/-! Appendix B.2, lines 5252–5266. Labels a,b,c select the three local pairs
(i,j), (j,k), (i,k). The only compatible selections are the diagonal ones. -/

namespace Q484.Perimeter

def TriangleMatching (n m : ℕ) : Prop :=
  ∃ i j k : Fin m → Fin n, ∀ a b c, i a = i c → j a = j b → k b = k c →
    a = b ∧ b = c

theorem triangle_matching_of_free {N : ℕ} {F : Finset ℕ}
    (hF : F ⊆ Finset.range N) (hf : ThreeAPFree (F : Set ℕ)) :
    TriangleMatching (4 * N) (2 * N * F.card) := by
  let e := (Fintype.equivFinOfCardEq
    (show Fintype.card (Fin (2 * N) × ↥F) = 2 * N * F.card by simp)).symm
  let i (a : Fin (2 * N * F.card)) := (e a).1.val
  let d (a : Fin (2 * N * F.card)) := (e a).2.val
  have hi (a) : i a < 2 * N := (e a).1.isLt
  have hd (a) : d a < N := Finset.mem_range.mp (hF (e a).2.property)
  have he {a b} (h : i a = i b) (h' : d a = d b) : a = b :=
    e.injective (Prod.ext (Fin.ext h) (Subtype.ext h'))
  refine ⟨fun a => ⟨i a, by have := hi a; omega⟩,
    fun a => ⟨i a + d a + 1, by have := hi a; have := hd a; omega⟩,
    fun a => ⟨i a + 2 * (d a + 1), by have := hi a; have := hd a; omega⟩, ?_⟩
  intro a b c hac hab hbc
  have h₁ : i a = i c := congrArg (@Fin.val (4 * N)) hac
  have h₂ : i a + d a + 1 = i b + d b + 1 := congrArg Fin.val hab
  have h₃ : i b + 2 * (d b + 1) = i c + 2 * (d c + 1) := congrArg Fin.val hbc
  have h : d a + d b = d c + d c := by omega
  have h' : d a = d c := hf (e a).2.property (e c).2.property (e b).2.property h
  exact ⟨he (by omega) (by omega), he (by omega) (by omega)⟩

open Real

theorem triangle_matching_large (N : ℕ) (hN : 0 < N) :
    ∃ m : ℕ, 0 < m ∧ TriangleMatching (4 * N) m ∧
      2 * log N - 4 * √(log N) ≤ log m := by
  obtain ⟨F, hF, hc, hf⟩ := rothNumberNat_spec N
  have h : (N : ℝ) * exp (-4 * √(log N)) ≤ (F.card : ℝ) := by
    rw [hc]
    exact Behrend.roth_lower_bound
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hp := lt_of_lt_of_le (mul_pos hn (exp_pos _)) h
  have hc' : 0 < F.card := by exact_mod_cast hp
  refine ⟨2 * N * F.card, by positivity, triangle_matching_of_free hF hf, ?_⟩
  have hh := Real.log_le_log (mul_pos hn (exp_pos _)) h
  rw [Real.log_mul hn.ne' (exp_pos _).ne', Real.log_exp] at hh
  push_cast
  rw [Real.log_mul (show (2 : ℝ) * N ≠ 0 by positivity) hp.ne',
    Real.log_mul (show (2 : ℝ) ≠ 0 by norm_num) hn.ne']
  linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]

/-- The finite comparison is the spectral monotonicity rule for restricting
the three local pair bases to an induced diagonal. -/
theorem triangle_price_le {price total : ℝ} (hp : 0 ≤ price) (ht : 0 ≤ total)
    (compare : ∀ n m : ℕ, 0 < n → 0 < m → TriangleMatching n m →
      Real.log m * price ≤ Real.log n * total) :
    2 * price ≤ total := by
  by_contra! h
  have gap : 0 < 2 * price - total := sub_pos.mpr h
  let B := max 1 ((4 * price + log 4 * total) / (2 * price - total))
  obtain ⟨N, hN⟩ := exists_nat_gt (exp (B ^ 2))
  have hn : 0 < (N : ℝ) := (exp_pos _).trans hN
  have hn' : 0 < N := by exact_mod_cast hn
  obtain ⟨m, hm, he, hsize⟩ := triangle_matching_large N hn'
  have hc := (mul_le_mul_of_nonneg_right hsize hp).trans
    (compare (4 * N) m (by positivity) hm he)
  push_cast at hc
  rw [Real.log_mul (show (4 : ℝ) ≠ 0 by norm_num) hn.ne'] at hc
  have hlog : B ^ 2 < log N := (Real.lt_log_iff_exp_lt hn).mpr hN
  have hs : B < √(log N) := by
    exact lt_of_le_of_lt (le_abs_self B)
      (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg B) hlog)
  have hs₁ : 1 < √(log N) := (le_max_left _ _).trans_lt hs
  have hs₂ := (div_lt_iff₀ gap).mp ((le_max_right _ _).trans_lt hs)
  have hh := mul_lt_mul_of_pos_right hs₂ (lt_trans zero_lt_one hs₁)
  have h₄ := mul_le_mul_of_nonneg_right hs₁.le
    (mul_nonneg (Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)) ht)
  have hsquare := Real.sq_sqrt ((sq_nonneg B).trans hlog.le)
  linarith only [hc, hh, h₄, congrArg (fun x : ℝ => x * (2 * price - total)) hsquare]

end Q484.Perimeter
