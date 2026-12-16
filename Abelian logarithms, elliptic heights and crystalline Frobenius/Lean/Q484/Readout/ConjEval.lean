import Q484.Readout.Truncate

namespace Q484.Readout
open Polynomial Finset

theorem eval_map_conj (P : Polynomial ℂ) (z : ℂ) :
    (P.map (starRingEnd ℂ)).eval z = star (P.eval (star z)) := by
  rw [Polynomial.eval_map]
  have h : P.eval₂ (starRingEnd ℂ) ((starRingEnd ℂ) (star z)) =
      (starRingEnd ℂ) (P.eval (star z)) := Polynomial.eval₂_at_apply _ _
  simpa only [starRingEnd_apply, star_star] using h

theorem truncateAt_map_conj (r m : ℕ) (P : Polynomial ℂ) :
    truncateAt r m (P.map (starRingEnd ℂ)) = star (truncateAt r m P) := by
  change ((P.map (starRingEnd ℂ)).eval 2 -
    ∑ i ∈ range (r-m), (P.map (starRingEnd ℂ)).coeff i * 2^i) / 2^r =
    (starRingEnd ℂ) ((P.eval 2 - ∑ i ∈ range (r-m), P.coeff i * 2^i) / 2^r)
  rw [eval_map_conj, map_div₀, map_sub, map_sum]
  simp only [Polynomial.coeff_map, map_mul, map_pow, map_ofNat, starRingEnd_apply, star_ofNat]

end Q484.Readout



