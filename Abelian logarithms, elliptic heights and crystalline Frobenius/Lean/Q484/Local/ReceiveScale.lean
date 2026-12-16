import Q484.Local.BallPlaces
import Q484.Division.Receive

namespace Q484.Local
open NumberField IsDedekindDomain Q484.Division Module

variable {Base : Type} [Field Base] [NumberField Base]
    (F : Type) [Field F] [NumberField F] [Algebra Base F]
    (p : ℕ) [hp : Fact p.Prime]
    (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [hw : place.LiesOver (Ideal.span {(p : ℤ)})]
    (v : ↥(primesOverFinset place (𝓞 F)))

include hp hw in
theorem receive_scale_pos :
    0 < ballWeight p (vPrime (NeZero.ne place) v) * (finrank ℚ F : ℝ) := by
  let q := vPrime (NeZero.ne place) v
  have ht := (FinitePlace.norm_lt_one_iff_mem F q (p : 𝓞 F)).mpr
    (placeAbove_mem (NeZero.ne place) v hw)
  rw [map_natCast] at ht
  have hn := Real.log_neg ((FinitePlace.mk q).val.pos
    (show (p : F) ≠ 0 by exact_mod_cast hp.out.ne_zero)) ht
  have hd : 0 < (finrank ℚ F : ℝ) := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F))
  exact mul_pos (div_pos (div_pos (neg_pos.mpr hn) hd)
    (Real.log_pos (by exact_mod_cast hp.out.one_lt))) hd

theorem receive_scale (x : F) :
    FinitePlace.mk (vPrime (NeZero.ne place) v) x =
      ‖algebraMap F (receiveField F p place v) x‖ ^
        (ballWeight p (vPrime (NeZero.ne place) v) * (finrank ℚ F : ℝ)) := by
  let q := vPrime (NeZero.ne place) v
  have ht := (FinitePlace.norm_lt_one_iff_mem F q (p : 𝓞 F)).mpr
    (placeAbove_mem (NeZero.ne place) v hw)
  rw [map_natCast] at ht
  have hn := Real.log_neg ((FinitePlace.mk q).val.pos
    (show (p : F) ≠ 0 by exact_mod_cast hp.out.ne_zero)) ht
  have hd : 0 < (finrank ℚ F : ℝ) := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F))
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.out.one_lt)
  have he : (-Real.log p / Real.log (FinitePlace.mk q (p : F))) *
      (ballWeight p q * (finrank ℚ F : ℝ)) = 1 := by
    unfold ballWeight
    have hn' : Real.log (FinitePlace.mk q (p : F)) ≠ 0 := hn.ne
    field_simp [hn', hd.ne', hl.ne']
    <;> ring
  rw [norm_valuedCompletion]
  change FinitePlace.mk q x = (FinitePlace.mk q x ^
    (-Real.log p / Real.log (FinitePlace.mk q (p : F)))) ^
    (ballWeight p q * (finrank ℚ F : ℝ))
  have hx : 0 ≤ FinitePlace.mk q x := (FinitePlace.mk q).val.nonneg x
  rw [← Real.rpow_mul hx, he, Real.rpow_one]

theorem receive_scale_le (x : F) (B : ℝ) (hB : 0 ≤ B) :
    FinitePlace.mk (vPrime (NeZero.ne place) v) x ≤
      B ^ (ballWeight p (vPrime (NeZero.ne place) v) * (finrank ℚ F : ℝ)) ↔
      ‖algebraMap F (receiveField F p place v) x‖ ≤ B := by
  rw [receive_scale F p place v x]
  exact Real.rpow_le_rpow_iff (norm_nonneg _) hB (receive_scale_pos F p place v)

end Q484.Local

