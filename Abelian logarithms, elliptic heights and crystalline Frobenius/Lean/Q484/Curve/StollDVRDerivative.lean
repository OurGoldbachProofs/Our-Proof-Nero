import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring

namespace Q484.Curve

theorem stollDVRDerivative {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (π : R) (expand : R →ₐ[k] PowerSeries k) (param : expand π = PowerSeries.X)
    (D : Derivation k R R) (norm : D π = 1)
    (res : ∀ r : R, ∃ c : k, π ∣ r - algebraMap k R c) (r : R) :
    PowerSeries.derivative (expand r) = expand (D r) := by
  let err (s : R) := PowerSeries.derivative (expand s) - expand (D s)
  have step (a : R) : ∃ s : R, err a = err s * PowerSeries.X := by
    obtain ⟨c,s,hs⟩ := res a
    refine ⟨s, ?_⟩
    unfold err
    rw [sub_eq_iff_eq_add.mp hs]
    simp only [map_add, map_mul, expand.commutes, param, Derivation.leibniz,
      Derivation.map_algebraMap, norm, PowerSeries.derivative_X, smul_eq_mul,
      map_one, map_zero]
    ring
  have coeff (n : ℕ) (a : R) : PowerSeries.coeff n (err a) = 0 := by
    induction n generalizing a with
    | zero =>
      obtain ⟨s,hs⟩ := step a
      rw [hs, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
        PowerSeries.constantCoeff_X, mul_zero]
    | succ n ih =>
      obtain ⟨s,hs⟩ := step a
      rw [hs]
      simpa only [pow_one] using (PowerSeries.coeff_mul_X_pow (err s) 1 n).trans (ih s)
  apply sub_eq_zero.mp
  exact PowerSeries.ext fun n => (coeff n r).trans (map_zero (PowerSeries.coeff n)).symm

end Q484.Curve
