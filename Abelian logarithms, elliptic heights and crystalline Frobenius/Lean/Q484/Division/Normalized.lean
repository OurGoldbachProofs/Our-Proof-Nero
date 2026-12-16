import Mathlib

namespace Q484.Division
open NumberField IsDedekindDomain
noncomputable section

variable {F : Type*} [Field F] [NumberField F]
  (p : ℕ) (v : HeightOneSpectrum (𝓞 F)) (hp : p.Prime) (h : (p : 𝓞 F) ∈ v.asIdeal)

include hp h in
private theorem finite_prime_log_neg : Real.log (FinitePlace.mk v (p : F)) < 0 := by
  apply Real.log_neg ((FinitePlace.mk v).val.pos (by exact_mod_cast hp.ne_zero))
  have ht := (FinitePlace.norm_lt_one_iff_mem F v (p : 𝓞 F)).mpr h
  rw [map_natCast] at ht
  exact ht

include hp h in
private theorem norm_exponent_pos :
    0 < -Real.log p / Real.log (FinitePlace.mk v (p : F)) :=
  div_pos_of_neg_of_neg (neg_neg_of_pos (Real.log_pos (by exact_mod_cast hp.one_lt)))
    (finite_prime_log_neg p v hp h)

private theorem finite_power_max (t : ℝ) (ht : 0 < t) (x y : F) :
    FinitePlace.mk v (x + y) ^ t ≤ max (FinitePlace.mk v x ^ t) (FinitePlace.mk v y ^ t) := by
  have ha := map_add_le_max (FinitePlace.mk v) x y
  rcases le_total (FinitePlace.mk v x) (FinitePlace.mk v y) with hxy | hyx
  · rw [max_eq_right hxy] at ha
    exact le_max_of_le_right (Real.rpow_le_rpow ((FinitePlace.mk v).val.nonneg _) ha ht.le)
  · rw [max_eq_left hyx] at ha
    exact le_max_of_le_left (Real.rpow_le_rpow ((FinitePlace.mk v).val.nonneg _) ha ht.le)

private def finitePower (t : ℝ) (ht : 0 < t) : AbsoluteValue F ℝ where
  toFun x := FinitePlace.mk v x ^ t
  map_mul' x y := by
    rw [map_mul]
    exact Real.mul_rpow ((FinitePlace.mk v).val.nonneg x) ((FinitePlace.mk v).val.nonneg y)
  nonneg' x := Real.rpow_nonneg ((FinitePlace.mk v).val.nonneg x) _
  eq_zero' x := by
    constructor
    · intro hx
      by_contra hn
      exact (Real.rpow_pos_of_pos ((FinitePlace.mk v).val.pos hn) t).ne' hx
    · rintro rfl
      rw [map_zero, Real.zero_rpow ht.ne']
  add_le' x y := (finite_power_max v t ht x y).trans
    (max_le (le_add_of_nonneg_right (Real.rpow_nonneg ((FinitePlace.mk v).val.nonneg y) t))
      (le_add_of_nonneg_left (Real.rpow_nonneg ((FinitePlace.mk v).val.nonneg x) t)))

def pNorm : AbsoluteValue F ℝ :=
  finitePower v _ (norm_exponent_pos p v hp h)

theorem pNorm_nonarch : IsNonarchimedean (pNorm p v hp h) :=
  finite_power_max v _ (norm_exponent_pos p v hp h)

theorem pNorm_prime : pNorm p v hp h (p : F) = (p : ℝ)⁻¹ := by
  have ht : 0 < FinitePlace.mk v (p : F) :=
    (FinitePlace.mk v).val.pos (by exact_mod_cast hp.ne_zero)
  change FinitePlace.mk v (p : F) ^ (-Real.log p / Real.log (FinitePlace.mk v (p : F))) = _
  rw [Real.rpow_def_of_pos ht, mul_div_cancel₀ _ (finite_prime_log_neg p v hp h).ne,
    Real.exp_neg, Real.exp_log (by exact_mod_cast hp.pos : 0 < (p : ℝ))]

theorem pNorm_le_one_iff (x : F) : pNorm p v hp h x ≤ 1 ↔ v.valuation F x ≤ 1 := by
  have ht := norm_exponent_pos p v hp h
  change FinitePlace.mk v x ^ (-Real.log p / Real.log (FinitePlace.mk v (p : F))) ≤ 1 ↔ _
  have he := Real.rpow_le_rpow_iff ((FinitePlace.mk v).val.nonneg x) (by norm_num : (0 : ℝ) ≤ 1) ht
  rw [Real.one_rpow] at he
  change FinitePlace.mk v x ^ _ ≤ 1 ↔ FinitePlace.mk v x ≤ 1 at he
  rw [he, FinitePlace.mk_apply, FinitePlace.norm_embedding']
  exact_mod_cast WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal v)

theorem pNorm_unit (u : 𝓞 F) (hu : u ∉ v.asIdeal) : pNorm p v hp h (u : F) = 1 := by
  have he : FinitePlace.mk v (u : F) = 1 := (FinitePlace.norm_eq_one_iff_notMem F v u).mpr hu
  change FinitePlace.mk v (u : F) ^ (-Real.log p / Real.log (FinitePlace.mk v (p : F))) = 1
  rw [he, Real.one_rpow]

end
end Q484.Division
