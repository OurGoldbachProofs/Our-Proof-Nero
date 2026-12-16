import Mathlib

namespace Q484.Criterion

private theorem receivingDyadic {x y a b : ℝ} (hy : 0 ≤ y)
    (hx : x ≤ (2 : ℝ)^a) (hb : y ≤ (2 : ℝ)^b) :
    x*y ≤ (2 : ℝ)^(a+b) := by
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul hx hb hy (by positivity)

/-- Keep the distinguished embedding's approximation loss separate from
the global bound used for rounded traces. -/
theorem receivingErrorSum {Place Node : Type} [Fintype Node] (s : Finset Place)
    {q w : ℕ} {localLoss globalSize fieldSize err b : ℝ} {f h c e : ℝ}
    (hg : 0 ≤ globalSize) (herr : 0 ≤ err)
    (hl : localLoss ≤ 1 / (2 : ℝ)^w)
    (hglobal : globalSize ≤ (2 : ℝ)^h) (hf : fieldSize ≤ (2 : ℝ)^f)
    (hc : (s.card : ℝ) * Fintype.card Node ≤ (2 : ℝ)^c)
    (he : err ≤ (2 : ℝ)^e) (hb : b ≤ 1 / (2 : ℝ)^w)
    (hq : f + h + w ≤ (q : ℝ)) (hs : c + e + w ≤ 0) :
    localLoss + fieldSize * (2 : ℝ)^(-(q : ℤ)) * globalSize +
      (∑ _v ∈ s, ∑ _i : Node, err) + b ≤ 4 / (2 : ℝ)^w := by
  have hi : (2 : ℝ)^(-(w : ℝ)) = 1 / (2 : ℝ)^w := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div]
  have hq' : (2 : ℝ)^(-(q : ℤ)) ≤ (2 : ℝ)^(-(q : ℝ)) := by
    rw [zpow_neg, zpow_natCast, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_natCast]
  have htrace := (receivingDyadic hg (receivingDyadic (by positivity) hf hq') hglobal).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : f + -(q : ℝ) + h ≤ -(w : ℝ)))
  have hsum := (receivingDyadic herr hc he).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : c + e ≤ -(w : ℝ)))
  rw [hi] at htrace hsum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  exact (add_le_add (add_le_add (add_le_add hl htrace) hsum) hb).trans_eq (by ring)

end Q484.Criterion
