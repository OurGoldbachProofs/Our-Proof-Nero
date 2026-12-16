import Q484.Signed.ElementaryModel
import Q484.Signed.LengthPi
import Q484.Signed.CyclicLength
import Q484.Signed.LambdaPrime

namespace Q484.Signed
open scoped Classical
attribute [local instance] lambdaNormalization

theorem isLocalCharacteristic_cyclic {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [NormalizationMonoid R] [DecidableEq R]
    {a : R} (ha : a ≠ 0) : IsLocalCharacteristic (R ⧸ Ideal.span {a}) a := by
  refine ⟨ha, ?_⟩
  intro q hq P hP he
  exact cyclic_length hq he ha

set_option maxHeartbeats 1500000 in
theorem ElementaryModel.localCharacteristic {p : ℕ} [Fact p.Prime] {D : Type*}
    [AddCommGroup D] [Module ℤ_[p] D] [Module (PowerSeries ℤ_[p]) D]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) D] {E : Module.End ℤ_[p] D} {ξ : PowerSeries ℤ_[p]}
    (model : ElementaryModel p E ξ) : IsLocalCharacteristic D ξ := by
  induction model with
  | primary E hE n e =>
    apply IsLocalCharacteristic.of_equiv e
    have hp : (p : PowerSeries ℤ_[p]) ≠ 0 := by
      intro hz
      have h : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      exact h (by simpa using congrArg (PowerSeries.constantCoeff (R := ℤ_[p])) hz)
    rw [map_natCast, ← Finset.prod_pow_eq_pow_sum]
    exact isLocalCharacteristic_pi (fun i => isLocalCharacteristic_cyclic (pow_ne_zero (n i) hp))
  | distinguished hf E R e hE hR tail ih =>
    apply IsLocalCharacteristic.of_equiv e
    refine IsLocalCharacteristic.prod (isLocalCharacteristic_cyclic ?_) ih
    simpa using hf.monic.ne_zero

end Q484.Signed

