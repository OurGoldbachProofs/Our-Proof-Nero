import GapsExact
import GapsTransferAll
import GapsOverlapSharp
open Finset Filter
open scoped Classical
namespace Gaps

theorem singular_mean_real (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) →
    ∀ y : ℝ, 1 ≤ y →
    ∑ A ∈ (range (⌊y⌋₊+1)).powersetCard D, singular P A ≤ C * y^D := by
  obtain ⟨C,hC,mean⟩ := singular_mean D
  refine ⟨C,hC,?_⟩
  intro P hp y hy
  exact (mean P hp _ (Nat.le_floor (by simpa using hy)) D le_rfl).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by linarith)) _) hC.le)

theorem Sieve.Estimates.real_density (h : Sieve.Estimates) {R α : ℝ}
    (hR : 1 < R) (hα : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∀ π : Equiv.Perm (Fin 3),
      c * X / Real.log X ≤ (((Ioc ⌊X⌋₊ ⌊2*X⌋₊).filter
        (Density.Good R π (c * Real.log X) (α * Real.log X))).card : ℝ) := by
  obtain ⟨δ,hδ,many⟩ := h.density hR hα
  refine ⟨δ/2,by positivity,?_⟩
  filter_upwards [tendsto_nat_floor_atTop.eventually many,eventually_ge_atTop (2:ℝ)] with X hX hx
  intro π
  have floor : (2:ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast (Nat.le_floor (by simpa using hx) : 2 ≤ ⌊X⌋₊)
  have hl : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hu : X ≤ 2 * ⌊X⌋₊ := by linarith [Nat.lt_floor_add_one X]
  have small := Real.log_le_log (by linarith : (0:ℝ) < ⌊X⌋₊) hl
  have big : Real.log X ≤ 2 * Real.log ⌊X⌋₊ := by
    have hpow : X ≤ (⌊X⌋₊:ℝ)^2 := by nlinarith
    simpa using Real.log_le_log (by linarith : 0 < X) hpow
  have lp := Real.log_pos (by linarith : (1:ℝ) < ⌊X⌋₊)
  have xp := Real.log_pos (by linarith : 1 < X)
  have pos : 0 ≤ X := by linarith
  refine le_trans ?_ (le_trans (hX π) ?_)
  · rw [div_le_div_iff₀ xp lp]
    apply mul_le_mul _ small lp.le (by positivity)
    nlinarith
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    obtain ⟨hp,d,r,o,s,l,u⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hp).1, (mem_Ioc.mp hp).2.trans ?_⟩,
      d,r,o,s,fun i => ?_,u.trans_le (mul_le_mul_of_nonneg_left small hα.le)⟩
    · exact Nat.le_floor (by push_cast; linarith)
    · exact lt_of_le_of_lt (by nlinarith) (l i)
#print axioms singular_mean_real
#print axioms Sieve.Estimates.real_density
end Gaps
