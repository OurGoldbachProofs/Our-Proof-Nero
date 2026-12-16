import Q473Plus.Exact.CoreSimple
import Q473Plus.Exact.Lattice
namespace Q473Plus.Exact
open Matrix Module
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))

theorem integral_action (g : H) (x : N → ℤ_[p]) :
    integralInclusion (g.val.val *ᵥ x) = rationalAction H g (integralInclusion x) := by
  ext i
  change ((∑ j : N, g.val.val i j * x j : ℤ_[p]) : ℚ_[p]) =
    ∑ j : N, (g.val.val i j : ℚ_[p]) * (x j : ℚ_[p])
  exact (map_sum (algebraMap ℤ_[p] ℚ_[p]) _ _).trans
    (Finset.sum_congr rfl fun j _ => map_mul (algebraMap ℤ_[p] ℚ_[p]) _ _)

theorem saturated_reduction (W : Submodule ℚ_[p] (N → ℚ_[p]))
    (x : N → ℤ_[p]) (hx : integralInclusion x ∈ W) :
    jointReduction 1 x = 0 ↔
      ∃ y : N → ℤ_[p], integralInclusion y ∈ W ∧ x = (p : ℤ_[p]) • y := by
  constructor
  · intro h
    have div (j : N) : ∃ z : ℤ_[p], x j = (p : ℤ_[p]) * z := by
      have e : PadicInt.toZModPow 1 (x j) = 0 := congrFun h j
      rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton,pow_one] at e
      exact e
    choose y hy using div
    have eq : x = (p : ℤ_[p]) • y := funext hy
    refine ⟨y,?_,eq⟩
    rw [eq,map_smul] at hx
    have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have he : (p : ℚ_[p]) • integralInclusion y ∈ W := by
      simpa only [Nat.cast_smul_eq_nsmul] using hx
    exact (W.smul_mem_iff hp).mp he
  · rintro ⟨y,_,rfl⟩
    funext i
    change PadicInt.toZModPow 1 ((p : ℤ_[p]) * y i) = 0
    rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton,pow_one]
    exact dvd_mul_right _ _
end Q473Plus.Exact
