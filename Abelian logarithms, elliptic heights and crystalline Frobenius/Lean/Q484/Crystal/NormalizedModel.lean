import Q484.Crystal.ModelDenominator

namespace Q484.Crystal

open Polynomial

/-- An affine open of the normalization embeds in the original field,
and the embedding contains all the chosen coefficients simultaneously. -/
theorem normalized_model (k : Type*) [Field k] {L ι : Type*} [Field L]
    [Algebra k[X] L] [Algebra (RatFunc k) L] [IsScalarTower k[X] (RatFunc k) L]
    [Algebra.IsAlgebraic (RatFunc k) L] [Fintype ι] (x : ι → L) :
    ∃ b : integralClosure k[X] L, b ≠ 0 ∧
      ∃ φ : Localization.Away b →+* L, Function.Injective φ ∧
        (∀ a : integralClosure k[X] L,
          φ (algebraMap (integralClosure k[X] L) (Localization.Away b) a) = (a : L)) ∧
        ∃ c : ι → Localization.Away b, ∀ i, φ (c i) = x i := by
  obtain ⟨b, hb, hx⟩ := polynomial_model_denominator k x
  let B := integralClosure k[X] L
  let q := algebraMap B (Localization.Away b)
  have hn : (b : L) ≠ 0 := fun h => hb (Subtype.ext h)
  have hu : IsUnit (algebraMap B L b) := isUnit_iff_ne_zero.mpr hn
  let φ : Localization.Away b →+* L := IsLocalization.Away.lift b hu
  have he (a : B) : φ (q a) = (a : L) := IsLocalization.Away.lift_eq b hu a
  refine ⟨b, hb, φ, ?_, he, ?_⟩
  · intro u w huw
    apply sub_eq_zero.mp
    let z := u - w
    change z = 0
    have hz : φ z = 0 := by rw [show z = u - w from rfl, map_sub, huw, sub_self]
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers b) z
    change z * q s.val = q a at hs
    have ha := congrArg φ hs
    rw [map_mul, hz, zero_mul, he] at ha
    have hzero : a = 0 := Subtype.ext ha.symm
    rw [hzero, map_zero] at hs
    have hsu : IsUnit (q s.val) := IsLocalization.map_units (Localization.Away b) s
    obtain ⟨v, hv⟩ := hsu.exists_right_inv
    calc
      z = z * (q s.val * v) := by rw [hv, mul_one]
      _ = 0 := by rw [← mul_assoc, hs, zero_mul]
  · have hunit : IsUnit (q b) :=
      IsLocalization.map_units (Localization.Away b)
        (⟨b, Submonoid.mem_powers b⟩ : Submonoid.powers b)
    obtain ⟨v, hv⟩ := hunit.exists_right_inv
    refine ⟨fun i => q ⟨(b : L) * x i, hx i⟩ * v, fun i => ?_⟩
    have hv' := congrArg φ hv
    rw [map_mul, he, map_one] at hv'
    rw [map_mul, he]
    change (b : L) * x i * φ v = x i
    rw [mul_right_comm, hv', one_mul]

end Q484.Crystal
