import Mathlib

namespace Q484.Height
open IsLocalRing Polynomial

abbrev algebraicLocal (W : Type*) [CommRing W] := Subalgebra.algebraicClosure ℤ W

variable {W : Type*} [CommRing W] [IsDomain W] [CharZero W]

theorem algebraicLocal_unit (x : algebraicLocal W) :
    IsUnit x ↔ IsUnit (x : W) := by
  refine ⟨fun h => h.map (algebraicLocal W).val, fun h => ?_⟩
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp h
  have ha : IsAlgebraic ℤ y :=
    IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero h.ne_zero)
      (show IsAlgebraic ℤ (x : W) from x.property) (by rw [hy]; exact isAlgebraic_one)
  exact isUnit_iff_exists_inv.mpr ⟨⟨y, ha⟩, Subtype.ext hy⟩

instance algebraicLocal_local [IsLocalRing W] : IsLocalRing (algebraicLocal W) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x =>
    (isUnit_or_isUnit_one_sub_self (x : W)).imp (algebraicLocal_unit x).mpr
      (algebraicLocal_unit (1 - x)).mpr

theorem algebraicLocal_mem [IsLocalRing W] (x : algebraicLocal W) :
    x ∈ maximalIdeal (algebraicLocal W) ↔ (x : W) ∈ maximalIdeal W :=
  not_congr (algebraicLocal_unit x)

instance algebraicLocal_henselian [HenselianLocalRing W] :
    HenselianLocalRing (algebraicLocal W) where
  is_henselian f hf a ha hu := by
    let i := algebraMap (algebraicLocal W) W
    have h₁ : (f.map i).eval (i a) ∈ maximalIdeal W := by
      rw [eval_map_apply]
      exact (algebraicLocal_mem _).mp ha
    have h₂ : IsUnit ((f.map i).derivative.eval (i a)) := by
      rw [derivative_map, eval_map_apply]
      exact hu.map i
    obtain ⟨b, hb, hc⟩ := HenselianLocalRing.is_henselian (f.map i) (hf.map i) (i a) h₁ h₂
    have hint : IsIntegral (algebraicLocal W) b := by
      refine ⟨f, hf, ?_⟩
      rw [← eval_map]
      exact hb
    have halg : IsAlgebraic ℤ b := hint.isAlgebraic.restrictScalars ℤ
    let y : algebraicLocal W := ⟨b, halg⟩
    refine ⟨y, ?_, (algebraicLocal_mem _).mpr hc⟩
    apply Subtype.ext
    change i (f.eval y) = i 0
    rw [map_zero, ← eval_map_apply]
    exact hb

end Q484.Height
