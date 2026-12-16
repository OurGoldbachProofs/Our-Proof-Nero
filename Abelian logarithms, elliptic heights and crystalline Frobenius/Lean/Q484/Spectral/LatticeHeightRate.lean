import Mathlib

namespace Q484.Spectral
open Filter

theorem latticeScale_strictMono (r : ℕ) :
    StrictMono (fun R : ℕ => R ^ (r + 2)) := by
  intro a b hab
  exact Nat.pow_lt_pow_left hab (by omega)

theorem latticeScale_atTop (r : ℕ) :
    Tendsto (fun R : ℕ => R ^ (r + 2)) atTop atTop :=
  (latticeScale_strictMono r).tendsto_atTop

theorem latticeScale_real_atTop (r : ℕ) :
    Tendsto (fun R : ℕ => ((R ^ (r + 2) : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (latticeScale_atTop r)

end Q484.Spectral
