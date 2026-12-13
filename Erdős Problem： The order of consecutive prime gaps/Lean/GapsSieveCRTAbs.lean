import GapsSieveCRTBase
open Finset
open scoped Classical
namespace Gaps.Sieve
noncomputable section

theorem crtEntry_le {p : ℕ} (hp : p.Prime) (h x : ℕ) :
    |crtEntry p h x| ≤ 1 := by
  have : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  unfold crtEntry
  split
  · norm_num
  · rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith)

theorem sum_crtEntry {p : ℕ} (hp : p.Prime) (h : ℕ) :
    ∑ x ∈ range p, |crtEntry p h x| ≤ 2 := by
  have pp : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  let a := (p - h%p)%p
  have ha : a ∈ range p := mem_range.mpr (Nat.mod_lt _ hp.pos)
  have uniq : ∀ x ∈ range p, p ∣ x+h → x=a := by
    intro x hx he
    have xx := mem_range.mp hx
    have red : p ∣ x + h%p := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod_mod]
      exact Nat.dvd_iff_mod_eq_zero.mp he
    have low := Nat.mod_lt h hp.pos
    by_cases hz : x+h%p = 0
    · have hh : h%p=0 := by omega
      simp [a, hh, show x=0 by omega]
    have pos := Nat.le_of_dvd (show 0<x+h%p by omega) red
    have e : x+h%p=p := by
      by_contra ne
      have d := Nat.le_of_dvd (show 0<x+h%p-p by omega) (Nat.dvd_sub red (dvd_refl p))
      omega
    unfold a
    rw [show p-h%p=x by omega,Nat.mod_eq_of_lt xx]
  rw [← add_sum_erase _ _ ha]
  have s : ∑ x ∈ (range p).erase a, |crtEntry p h x| =
      ∑ _x ∈ (range p).erase a, ((p:ℝ)-1)⁻¹ := by
    apply sum_congr rfl
    intro x hx
    have hne := (mem_erase.mp hx).1
    have hnot : ¬ p ∣ x+h := fun hdiv => hne (uniq x (mem_erase.mp hx).2 hdiv)
    rw [crtEntry,if_neg hnot,abs_of_pos (by positivity)]
  rw [s,sum_const,card_erase_of_mem ha,card_range,nsmul_eq_mul,Nat.cast_sub hp.one_lt.le,
      Nat.cast_one,mul_inv_cancel₀ (by linarith)]
  linarith [crtEntry_le hp h a]

variable {K : ℕ}
theorem crtProd_le {p : ℕ} (hp : p.Prime) (H : Fin K → ℕ) (a : Option ℕ)
    (z : (Fin K → ℕ) × (Fin K → ℕ)) (i : Fin K) (hi : p ∣ z.1 i ∨ p ∣ z.2 i)
    (x : ℕ) : |crtProd H a z p x| ≤ |crtEntry p (H i) x| := by
  have bound (s : Finset (Fin K)) : |∏ j ∈ s, crtEntry p (H j) x| ≤ 1 := by
    rw [abs_prod]
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi]
      exact (mul_le_of_le_one_right (abs_nonneg _) ih).trans (crtEntry_le hp _ _)
  have extract (s : Finset (Fin K)) (h : i ∈ s) :
      |∏ j ∈ s, crtEntry p (H j) x| ≤ |crtEntry p (H i) x| := by
    rw [← mul_prod_erase _ _ h,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (bound _)
  unfold crtProd
  split
  · rw [abs_mul]
    rcases hi with h|h
    · exact (mul_le_of_le_one_right (abs_nonneg _) (bound _)).trans
        (extract _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    · exact (mul_le_of_le_one_left (abs_nonneg _) (bound _)).trans
        (extract _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  · simp

#print axioms sum_crtEntry
#print axioms crtProd_le
end
end Gaps.Sieve
