import Mathlib

namespace Q484.Local
open Finset

variable {K : Type*} [NormedField K] [CharZero K] [CompleteSpace K]

private theorem chartGroupDegrees (F : ℕ × ℕ → K) (h : Summable F) :
    (∑' p, F p) = ∑' n : ℕ, ∑ p ∈ antidiagonal n, F p := by
  let e : (Σ n : ℕ, ↥(antidiagonal n)) ≃ ℕ × ℕ :=
    HasAntidiagonal.sigmaAntidiagonalEquivProd
  have hs : Summable (fun x => F (e x)) := e.summable_iff.mpr h
  rw [← e.tsum_eq F, hs.tsum_sigma]
  apply tsum_congr
  intro n
  conv_rhs => rw [← Finset.sum_finset_coe]
  rw [tsum_fintype] <;> rfl

/-- Composition of two translations along a common invariant derivation.
The double series is grouped by total derivative order. -/
theorem chartTranslationAdd {R : Type*} (D : R → R) (ev : R → K) (f : R) (x y : K)
    (hs : Summable (fun p : ℕ × ℕ =>
      ev (D^[p.1 + p.2] f) * (p.1.factorial : K)⁻¹ * x ^ p.1 *
        (p.2.factorial : K)⁻¹ * y ^ p.2)) :
    (∑' i : ℕ, (∑' j : ℕ, ev (D^[j] (D^[i] f)) * (j.factorial : K)⁻¹ * y ^ j) *
        (i.factorial : K)⁻¹ * x ^ i) =
      ∑' n : ℕ, ev (D^[n] f) * (n.factorial : K)⁻¹ * (x + y) ^ n := by
  let F : ℕ × ℕ → K := fun p =>
    ev (D^[p.1 + p.2] f) * (p.1.factorial : K)⁻¹ * x ^ p.1 *
      (p.2.factorial : K)⁻¹ * y ^ p.2
  have hf : Summable F := hs
  trans ∑' p, F p
  · rw [hf.tsum_prod]
    apply tsum_congr
    intro i
    rw [← tsum_mul_right, ← tsum_mul_right]
    apply tsum_congr
    intro j
    simp only [F, ← Function.iterate_add_apply, Nat.add_comm j i]
    ring
  rw [chartGroupDegrees F hf]
  apply tsum_congr
  intro n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => F (i,j)),
    add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have h : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have eq : (n.choose i : K) * (i.factorial : K) * ((n-i).factorial : K) =
      (n.factorial : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have hn : (n.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hi' : (i.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hj : ((n-i).factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n-i)
  simp only [F, Nat.add_sub_of_le h]
  field_simp
  <;> rw [← eq]
  <;> ring

/-- The double summability hypothesis follows on the same open disk
from separate bounds on iterates and inverse factorials. -/
theorem chartDoubleSummable {R : Type*} (D : R → R) (ev : R → K) (f : R) (x y : K)
    {M B p : ℝ} (hm : 0 ≤ M) (hb : 0 ≤ B) (hp : 0 ≤ p)
    (growth : ∀ n : ℕ, ‖ev (D^[n] f)‖ ≤ M * B ^ n)
    (fac : ∀ n : ℕ, ‖(n.factorial : K)⁻¹‖ ≤ p ^ n)
    (hx : B * p * ‖x‖ < 1) (hy : B * p * ‖y‖ < 1) :
    Summable (fun q : ℕ × ℕ =>
      ev (D^[q.1 + q.2] f) * (q.1.factorial : K)⁻¹ * x ^ q.1 *
        (q.2.factorial : K)⁻¹ * y ^ q.2) := by
  have ax : 0 ≤ B * p * ‖x‖ := by positivity
  have ay : 0 ≤ B * p * ‖y‖ := by positivity
  have h := (summable_geometric_of_lt_one ax hx).mul_of_nonneg
    (summable_geometric_of_lt_one ay hy) (fun n => pow_nonneg ax n) (fun n => pow_nonneg ay n)
  apply Summable.of_norm_bounded (h.mul_left M)
  rintro ⟨i,j⟩
  simp only [norm_mul, norm_pow, mul_pow]
  calc
    _ ≤ M * B ^ (i+j) * p ^ i * ‖x‖ ^ i * p ^ j * ‖y‖ ^ j := by
      gcongr
      · exact growth _
      · exact fac _
      · exact fac _
    _ = _ := by rw [pow_add]; ring

end Q484.Local
