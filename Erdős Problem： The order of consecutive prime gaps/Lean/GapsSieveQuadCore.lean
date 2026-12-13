import GapsSieveTenCRT
import GapsSieveBase
import GapsSieveCRTSingle
open Finset Filter
namespace Gaps.Sieve
variable {K W N : ℕ}
noncomputable def active (W N : ℕ) (f : (Fin K → ℕ) → ℝ) :=
  (box K W N).filter fun d => f d ≠ 0

theorem quadratic (H : Fin K → ℕ) (f : (Fin K → ℕ) → ℝ) (U A E T : ℝ)
    (P : ℕ → Prop) [DecidablePred P] (a : Option ℕ)
    (hu : 0 ≤ U) (ha : 0 ≤ A)
    (hb : ∀ d ∈ box K W N, |f d| ≤ U)
    (hc : (∑ z ∈ active W N f ×ˢ active W N f,
      |(∑ n ∈ Ioc N (2*N), if P n then crtFactor H z.1 n * crtFactor H z.2 n else 0) -
      A * crtMain H a z|) ≤ E)
    (ht : |(∑ d ∈ box K W N, ∑ e ∈ box K W N, f d * f e * crtMain H a (d,e)) -
      diag W N f| ≤ U^2*T) :
    |(∑ n ∈ Ioc N (2*N), if P n then poly W N H f n ^ 2 else 0) - A * diag W N f| ≤
      U^2 * (E + A*T) := by
  classical
  let D := active W N f
  have restr (g : (Fin K → ℕ) → (Fin K → ℕ) → ℝ) :
      (∑ z ∈ D ×ˢ D, f z.1 * f z.2 * g z.1 z.2) =
        ∑ d ∈ box K W N, ∑ e ∈ box K W N, f d * f e * g d e := by
    rw [sum_product]
    unfold D active
    simp only [sum_filter]
    apply sum_congr rfl
    intro d hd
    by_cases h : f d = 0
    · simp [h]
    rw [if_pos h]
    apply sum_congr rfl
    intro e he
    by_cases k : f e = 0 <;> simp [k]
  let r (z : (Fin K → ℕ) × (Fin K → ℕ)) :=
    (∑ n ∈ Ioc N (2*N), if P n then crtFactor H z.1 n * crtFactor H z.2 n else 0) -
    A * crtMain H a z
  have err : |∑ z ∈ D ×ˢ D, f z.1 * f z.2 * r z| ≤ U^2 * E := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hc (sq_nonneg U)))
    rw [mul_sum]
    apply sum_le_sum
    intro z hz
    rw [abs_mul, abs_mul, sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (hb _ (mem_filter.mp (mem_product.mp hz).1).1)
      (hb _ (mem_filter.mp (mem_product.mp hz).2).1) (abs_nonneg _) hu) (abs_nonneg _)
  have e : (∑ z ∈ D ×ˢ D, f z.1 * f z.2 * r z) =
      (∑ n ∈ Ioc N (2*N), if P n then poly W N H f n ^ 2 else 0) -
      A * ∑ d ∈ box K W N, ∑ b ∈ box K W N, f d * f b * crtMain H a (d,b) := by
    simp only [r, mul_sub, sum_sub_distrib]
    congr 1
    · simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro n hn
      by_cases h : P n
      · simp only [h, ite_true]
        rw [restr (fun d e => crtFactor H d n * crtFactor H e n)]
        simp only [poly, sq, sum_mul, mul_sum]
        apply sum_congr rfl
        intro d hd
        apply sum_congr rfl
        intro b hb'
        ring
      · simp [h]
    · rw [← restr (fun d b => crtMain H a (d,b)), mul_sum]
      exact sum_congr rfl fun z _ => by ring
  rw [e] at err
  have q := mul_le_mul_of_nonneg_left ht ha
  rw [← abs_of_nonneg ha, ← abs_mul] at q
  rw [abs_of_nonneg ha, mul_sub] at q
  rw [mul_add, show U^2 * (A*T) = A*(U^2*T) by ring]
  exact (abs_sub_le _ _ _).trans (add_le_add err q)
end Gaps.Sieve
