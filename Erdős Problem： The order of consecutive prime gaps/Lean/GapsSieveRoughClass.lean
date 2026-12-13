import Mathlib
open Finset
namespace Gaps.Sieve

theorem rough_class {W p : ℕ} (hp : p.Prime) (hw : ¬ p ∣ W) (b h : ℕ) :
    ∃ r : ℕ, r ≡ b [MOD W] ∧ p ∣ r+h ∧ ∀ (N : ℕ) (f : ℕ → ℝ),
      (∑ n ∈ Ioc N (2*N), if p ∣ n+h then (if n ≡ b [MOD W] then f n else 0) else 0) =
      ∑ n ∈ Ioc N (2*N), if n ≡ r [MOD W*p] then f n else 0 := by
  have co := Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr hw)
  obtain ⟨r,rb,rt⟩ := Nat.chineseRemainder co b (p*h-h)
  have div : p ∣ r + h := by
    apply ((rt.add_right h).dvd_iff (dvd_refl _)).mpr
    rw [Nat.sub_add_cancel (Nat.le_mul_of_pos_left h hp.pos)]
    exact dvd_mul_right _ _
  refine ⟨r,rb,div,fun N f => sum_congr rfl ?_⟩
  intro n _
  have eq : n ≡ r [MOD W*p] ↔ n ≡ b [MOD W] ∧ p ∣ n+h := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul co]
    refine ⟨fun x => ⟨x.1.trans rb,((x.2.add_right h).dvd_iff (dvd_refl _)).mpr div⟩,
      fun x => ⟨x.1.trans rb.symm,?_⟩⟩
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl h)
      ((Nat.modEq_zero_iff_dvd.mpr x.2).trans (Nat.modEq_zero_iff_dvd.mpr div).symm)
  by_cases a : p ∣ n+h <;> simp [eq,a]

#print axioms rough_class
end Gaps.Sieve
