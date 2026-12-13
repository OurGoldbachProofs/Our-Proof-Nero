import Mathlib
namespace Gaps.Fixed
open Finset
variable {K A L : ℕ} {e : Fin K → ℕ} {R : ℝ}

def shifts (A L : ℕ) (e : Fin K → ℕ) (x : Fin K) : ℕ :=
  ∑ i : Fin K with i < x, L * A ^ e i

structure Dominates (R : ℝ) (e : Fin K → ℕ) (H : Fin K → ℕ) : Prop where
  mono : StrictMono H
  larger : ∀ a b c d x : Fin K, a < b → c ≤ x → x < d →
    (∀ i, a ≤ i → i < b → e i < e x) → R * ↑(H b - H a) < (↑(H d - H c) : ℝ)

theorem shifts_zero (i : Fin K) (hi : i.val = 0) : shifts A L e i = 0 := by
  apply sum_eq_zero
  intro j hj
  have := (mem_filter.mp hj).2
  omega

theorem shifts_dvd (i : Fin K) : L ∣ shifts A L e i :=
  dvd_sum fun _ _ => dvd_mul_right _ _

private theorem diff {a b : Fin K} (hab : a ≤ b) :
    shifts A L e b - shifts A L e a = ∑ i ∈ Ico a b, L * A ^ e i := by
  unfold shifts
  have sub : (univ.filter fun i => i < a) ⊆ (univ.filter fun i => i < b) :=
    fun _ h => mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp h).2 hab⟩
  have eq : (univ.filter fun i => i < b) \ (univ.filter fun i => i < a) = Ico a b := by
    ext i
    simp [and_comm]
  rw [← eq]
  exact Nat.sub_eq_of_eq_add (sum_sdiff sub).symm

private theorem single {a b x : Fin K} (hx : a ≤ x) (hy : x < b) :
    L * A ^ e x ≤ shifts A L e b - shifts A L e a := by
  rw [diff (hx.trans hy.le)]
  exact single_le_sum (f := fun i => L * A ^ e i) (fun _ _ => Nat.zero_le _) (mem_Ico.mpr ⟨hx,hy⟩)

private theorem geometric (n : ℕ) (hA : 1 ≤ A) :
    (A - 1) * (∑ i ∈ range n, L * A^i) + L = L * A^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,add_right_comm,ih,pow_succ]
    have eA : A - 1 + 1 = A := Nat.sub_add_cancel hA
    calc
      _ = L * A ^ n * (A-1+1) := by ring
      _ = _ := by rw [eA]; ring

theorem shifts_dominate_le (hR : 1 ≤ R) (hA : R+1 ≤ A) (hL : 0 < L)
    (he : Function.Injective e) : Dominates R e (shifts A L e) := by
  have a1 : 1 ≤ A := by exact_mod_cast (show (1 : ℝ) ≤ A by linarith)
  constructor
  · intro a b hab
    have h := single (L := L) (A := A) (e := e) le_rfl hab
    exact Nat.sub_pos_iff_lt.mp (lt_of_lt_of_le (Nat.mul_pos hL (Nat.pow_pos a1)) h)
  intro a b c d x hab hc hd h
  have bound : shifts A L e b - shifts A L e a ≤ ∑ j ∈ range (e x), L * A ^ j := by
    rw [diff hab.le]
    have sub : (Ico a b).image e ⊆ range (e x) := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (h _ (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := fun j => L * A ^ j) sub
      (fun _ _ _ => Nat.zero_le _))
    rw [sum_image he.injOn]
  have lt : (A-1) * (shifts A L e b - shifts A L e a) < shifts A L e d - shifts A L e c := by
    apply lt_of_lt_of_le _ (single hc hd)
    rw [← geometric _ a1]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ bound) (Nat.lt_add_of_pos_right hL)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (show R ≤ ((A-1 : ℕ) : ℝ) by rw [Nat.cast_sub a1]; norm_num; linarith)
    (Nat.cast_nonneg _))
  exact_mod_cast lt

theorem shifts_dominate (hR : 1 < R) (hA : R+1 < A) (hL : 0 < L)
    (he : Function.Injective e) : Dominates R e (shifts A L e) :=
  shifts_dominate_le hR.le hA.le hL he

#print axioms shifts_dominate
end Gaps.Fixed

