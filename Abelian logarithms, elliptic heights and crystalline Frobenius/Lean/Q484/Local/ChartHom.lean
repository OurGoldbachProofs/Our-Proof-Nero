import Q484.Local.ChartProduct

namespace Q484.Local

variable {K R : Type*} [NormedField K] [CommRing R] [Algebra K R]
    [CompleteSpace K] [CharZero K]

theorem chartConstant (D : R →+ R)
    (constants : ∀ a : K, D (algebraMap K R a) = 0)
    (ev : R →ₐ[K] K) (z a : K) :
    (∑' n : ℕ, ev (D^[n] (algebraMap K R a)) * (n.factorial : K)⁻¹ * z ^ n) = a := by
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    cases n with
    | zero => exact (hn rfl).elim
    | succ n =>
      clear hn
      have hz : D^[n] (0 : R) = 0 := by
        induction n with
        | zero => rfl
        | succ m ih =>
          rw [Function.iterate_succ_apply', ih, map_zero]
      rw [Function.iterate_succ_apply, constants, hz, map_zero, zero_mul, zero_mul]

/-- The convergent exponential is a chart point, hence preserves all
equations of the chart algebra, including the inverse equations. -/
noncomputable def chartHom (D : R →+ R)
    (constants : ∀ a : K, D (algebraMap K R a) = 0)
    (leib : ∀ a b, D (a * b) = D a * b + a * D b)
    (ev : R →ₐ[K] K) (z : K)
    (abs : ∀ f, Summable (fun n : ℕ => ‖ev (D^[n] f) * (n.factorial : K)⁻¹ * z ^ n‖)) :
    R →ₐ[K] K where
  toFun f := ∑' n : ℕ, ev (D^[n] f) * (n.factorial : K)⁻¹ * z ^ n
  map_zero' := by simpa using chartConstant D constants ev z 0
  map_one' := by simpa using chartConstant D constants ev z 1
  map_mul' f g := chartProduct D leib ev f g z (abs f) (abs g)
  map_add' f g := by
    rw [← (abs f).of_norm.tsum_add (abs g).of_norm]
    apply tsum_congr
    intro n
    have ha : D^[n] (f + g) = D^[n] f + D^[n] g := by
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]
    simp only [ha, map_add, add_mul]
  commutes' a := chartConstant D constants ev z a

end Q484.Local
