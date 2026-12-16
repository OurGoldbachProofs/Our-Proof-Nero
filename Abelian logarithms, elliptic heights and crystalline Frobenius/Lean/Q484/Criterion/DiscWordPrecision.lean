import Q484.Criterion.DiscWordLoss
import Q484.Criterion.DiscExtended

namespace Q484.Criterion
open Q484.Smooth Q484.Tensor Q484.Division NumberField IsDedekindDomain MvPolynomial
open scoped Classical

theorem discWordPrecision {K : Type} [NormedField K] {a b : K}
    {X Y N n : ℕ} {u size prec m : ℝ}
    (hu : 0 ≤ u) (hs : 0 ≤ size) (hp : 0 ≤ prec) (hx : (X:ℝ) ≤ (2:ℝ)^u)
    (hy : (N:ℝ)*Y ≤ (2:ℝ)^prec)
    (hc : (u + size * ((Y:ℝ)+1)) * ((N:ℝ)+1) ≤ 9*prec)
    (hm : (u + size * ((Y:ℝ)+1)) * N ≤ m) (hn : n ≤ N) :
    let M := (2:ℝ)^size
    let B := max 1 (X:ℝ) * M^(Y+1)
    localPair (B^n) ((n:ℝ) * ((2:ℝ)^(-40*(2*prec)) * (Y:ℝ) * M^Y) * B^n) a b →
    localPair ((2:ℝ)^m) ((2:ℝ)^(-40*prec)) a b := by
  intro M B h
  obtain ⟨hb,hcost⟩ := discWordBudget hu hs hx hy hc
  have hcost' : (N:ℝ) * Y * B^(N+1) ≤ (2:ℝ)^(10*(2*prec)) :=
    hcost.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have h' := discWordLoss (Real.one_le_rpow (by norm_num) hs) hb hn hcost' h
  have hB : B ≤ (2:ℝ)^(u + size * ((Y:ℝ)+1)) := by
    unfold B M
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2), ← Nat.cast_one (R := ℝ), ← Nat.cast_add,
      Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
    exact mul_le_mul_of_nonneg_right (max_le (Real.one_le_rpow (by norm_num) hu) hx) (by positivity)
  have hb' : B^N ≤ (2:ℝ)^m := by
    refine (pow_le_pow_left₀ (by unfold B M; positivity) hB N).trans ?_
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hm
  exact ⟨h'.1.trans hb', h'.2.1.trans hb',
    h'.2.2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))⟩

end Q484.Criterion
