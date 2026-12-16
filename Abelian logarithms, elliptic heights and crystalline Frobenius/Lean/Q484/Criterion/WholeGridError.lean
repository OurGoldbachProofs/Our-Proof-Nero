import Q484.Scales.ReceivingMain
import Q484.Scales.ReceivingRest
import Q484.Criterion.ReceivingErrorSum

namespace Q484.Criterion
open Q484.Scales

theorem wholeGridError {Place Node : Type} [Fintype Node] (s : Finset Place)
    {U t w q : ℕ} {paths ε B fieldSize d z f c e err b tol : ℝ}
    (hu : 1024 ≤ U) (ht : t ≤ U^350) (hw : w ≤ U^350 + 2)
    (hp : Real.sqrt paths ≤ (2 : ℝ)^d) (hd : d ≤ (U : ℝ)^200)
    (he : 0 ≤ ε) (he' : ε ≤ (2 : ℝ)^U / 2^(U^400))
    (hB : 0 ≤ B) (hb : B ≤ (2 : ℝ)^z)
    (hf : 0 < fieldSize) (hlog : Real.logb 2 fieldSize ≤ f)
    (hq : f + d + z * t + w ≤ (q : ℝ))
    (herr : 0 ≤ err) (hc : (s.card : ℝ) * Fintype.card Node ≤ (2 : ℝ)^c)
    (he₁ : err ≤ (2 : ℝ)^e) (hs : c + e + w ≤ 0)
    (hb₁ : b ≤ 1 / (2 : ℝ)^w) (htol : 4 / (2 : ℝ)^w ≤ tol) :
    Real.sqrt paths * (t * ε * (1 + ε)^t) +
      fieldSize * (2 : ℝ)^(-(q : ℤ)) * (Real.sqrt paths * B^t) +
      (∑ _v ∈ s, ∑ _i : Node, err) + b ≤ tol := by
  have hpaths : Real.sqrt paths ≤ (2 : ℝ)^(U^200) := by
    refine hp.trans ?_
    rw [← Real.rpow_natCast (2 : ℝ) (U^200), Nat.cast_pow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hd
  obtain ⟨hn, hg, hfield, hq'⟩ := receiving_rest hp hB hb hf hlog hq
  exact (receivingErrorSum s hn herr (receiving_main hu ht hw hpaths he he')
    hg hfield hc he₁ hb₁ hq' hs).trans htol

end Q484.Criterion
