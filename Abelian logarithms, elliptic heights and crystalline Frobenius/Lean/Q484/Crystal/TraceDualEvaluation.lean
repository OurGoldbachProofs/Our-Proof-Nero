import Q484.Crystal.TraceConnectedTwo
import Q484.Crystal.TraceInfinityDetect

namespace Q484.Crystal
open PowerSeries

variable {L R : Type*} [CommRing L] [CommRing R]

/-- Evaluation on an infinitesimal point, using any truncation killing the parameter. -/
noncomputable def traceDualEval (i : L →+* R) (z : R) (n : ℕ) (hz : z ^ (n+2) = 0) :
    PowerSeries L →+* R where
  toFun f := Polynomial.eval₂RingHom i z (trunc (n+2) f)
  map_zero' := by simp
  map_one' := by rw [trunc_one, map_one]
  map_add' f g := by rw [map_add, map_add]
  map_mul' f g := by
    rw [← map_mul, ← sub_eq_zero, ← map_sub]
    have hd : Polynomial.X ^ (n+2) ∣
        trunc (n+2) (f*g) - trunc (n+2) f * trunc (n+2) g := by
      apply Polynomial.X_pow_dvd_iff.mpr
      intro j hj
      rw [Polynomial.coeff_sub, coeff_trunc, ite_eq_left hj, sub_eq_zero,
        coeff_mul_eq_coeff_trunc_mul_trunc f g hj, ← Polynomial.coe_mul,
        Polynomial.coeff_coe]
    obtain ⟨q,hq⟩ := hd
    rw [hq, map_mul, map_pow]
    simp [Polynomial.coe_eval₂RingHom, hz]

@[simp] theorem traceDualEval_X (i : L →+* R) (z : R) (n : ℕ) (hz : z ^ (n+2) = 0) :
    traceDualEval i z n hz X = z := by
  change (trunc (n+2) (X : PowerSeries L)).eval₂ i z = z
  rw [trunc_X, Polynomial.eval₂_X]

theorem trace_connected_two_nilpotent {K G : Type*} [Field K] [DecidableEq K] [CharP K 2]
    [AddCommGroup G] (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (red : G →+ E.Point) (β δ : AddMonoid.End G)
    (b d : AddMonoid.End E.Point) (t : ℤ) (sum : b + d = (t : AddMonoid.End E.Point))
    (odd : Odd t) [Finite d.ker] (even : Even (Nat.card d.ker))
    (compat : ∀ x, red (β x) = b (red x))
    (f : PowerSeries K) (hf : constantCoeff f = 0) (unit : IsUnit (coeff 1 f))
    (i : K →+* R) (param : G → R) (origin : param 0 = 0)
    (detect : ∀ y, red y = 0 → param y = 0 → y = 0)
    (nil : ∀ y, red y = 0 → IsNilpotent (param y))
    (action : ∀ y, red y = 0 → ∀ n : ℕ, param y ^ (n+2) = 0 →
      (trunc (n+2) f).eval₂ i (param y) = param (δ y))
    (a m : ℕ) (degree : ∀ x, δ (β x) = (2^a*m : ℕ) • x)
    (x : G) (torsion : (2^a : ℕ) • x = 0) : β x = 0 ↔ red x = 0 := by
  refine trace_connected_two (R := R) E red β δ b d t sum odd even compat f hf unit ?_
    a m degree x torsion
  intro y hy
  obtain ⟨n,hn⟩ := nil y hy
  have hz : param y ^ (n+2) = 0 := by rw [pow_add,hn,zero_mul]
  refine ⟨traceDualEval i (param y) n hz, ?_, ?_⟩
  · rw [traceDualEval_X]
    exact detect y hy
  · intro h
    exact (action y hy n hz).trans (by rw [h,origin])

theorem trace_connected_two_infinity {K G : Type*} [Field K] [DecidableEq K] [CharP K 2]
    [Algebra K R] [AddCommGroup G] (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (red : G →+ E.Point) (β δ : AddMonoid.End G)
    (b d : AddMonoid.End E.Point) (t : ℤ) (sum : b + d = (t : AddMonoid.End E.Point))
    (odd : Odd t) [Finite d.ker] (even : Even (Nat.card d.ker))
    (compat : ∀ x, red (β x) = b (red x))
    (f : PowerSeries K) (hf : constantCoeff f = 0) (unit : IsUnit (coeff 1 f))
    (chart : G → R × R) (origin : chart 0 = 0)
    (inj : Set.InjOn chart (↑red.ker : Set G))
    (eq : ∀ y, red y = 0 → pdInfinityEq E (chart y).1 (chart y).2 = 0)
    (nil : ∀ y, red y = 0 → IsNilpotent (chart y).1 ∧ IsNilpotent (chart y).2)
    (action : ∀ y, red y = 0 → ∀ n : ℕ, (chart y).1 ^ (n+2) = 0 →
      (trunc (n+2) f).eval₂ (algebraMap K R) (chart y).1 = (chart (δ y)).1)
    (a m : ℕ) (degree : ∀ x, δ (β x) = (2^a*m : ℕ) • x)
    (x : G) (torsion : (2^a : ℕ) • x = 0) : β x = 0 ↔ red x = 0 := by
  refine trace_connected_two_nilpotent E red β δ b d t sum odd even compat f hf unit
    (algebraMap K R) (fun y => (chart y).1) (by rw [origin]; rfl) ?_
    (fun y hy => (nil y hy).1) action a m degree x torsion
  intro y hy h
  have he := eq y hy
  rw [h] at he
  apply inj (show y ∈ red.ker from hy) red.ker.zero_mem
  rw [origin]
  exact Prod.ext h (trace_infinity_detect E _ (nil y hy).2 he)

end Q484.Crystal

