import Mathlib

namespace Q484.Signed
open Polynomial Finset

variable (q : ℕ) [Fact q.Prime]

private theorem den_pow (x : ℚ) (n : ℕ) : padicNorm q (x^n) = padicNorm q x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,padicNorm.mul,ih,pow_succ]

private theorem den_term (a d c : ℚ) (hu : padicNorm q a = 1) (hd : d ≠ 0)
    {i n : ℕ} (hi : i ≤ n) :
    padicNorm q (d^(2*n) * (c * (a/d^2)^i)) =
      padicNorm q c * padicNorm q d ^ (2*(n-i)) := by
  have e : d^(2*n) * (c * (a/d^2)^i) = c * a^i * d^(2*(n-i)) := by
    rw [div_pow,← pow_mul,show 2*n = 2*(n-i) + 2*i by omega,pow_add]
    field_simp
  rw [e,padicNorm.mul,padicNorm.mul,den_pow,den_pow,hu,one_pow,mul_one]

private theorem den_split (P : Polynomial ℚ) (a d : ℚ) (hu : padicNorm q a = 1)
    (hd : d ≠ 0) (hs : padicNorm q d < 1) (n : ℕ) (hn : P.natDegree ≤ n)
    (hc : ∀ i < n, padicNorm q (P.coeff i) * padicNorm q d < 1) :
    ∃ r t : ℚ, d^(2*n) * P.eval (a/d^2) = r + t ∧ padicNorm q r < 1 ∧
      padicNorm q t = padicNorm q (P.coeff n) := by
  rw [eval_eq_sum_range' (p := P) (n := n+1) (by omega),sum_range_succ,mul_add]
  refine ⟨_,_,rfl,?_,?_⟩
  · rw [Finset.mul_sum]
    apply padicNorm.sum_lt' _ zero_lt_one
    intro i hi
    have lt := mem_range.mp hi
    rw [den_term q a d _ hu hd lt.le]
    have hp : padicNorm q d ^ (2*(n-i)) ≤ padicNorm q d := by
      rw [show 2*(n-i) = (2*(n-i)-1)+1 by omega,pow_succ]
      exact mul_le_of_le_one_left (padicNorm.nonneg _) (pow_le_one₀ (padicNorm.nonneg _) hs.le)
    exact (mul_le_mul_of_nonneg_left hp (padicNorm.nonneg _)).trans_lt (hc i lt)
  · rw [den_term q a d _ hu hd le_rfl,Nat.sub_self,mul_zero,pow_zero,mul_one]

private theorem den_both (A B : Polynomial ℚ) (ha : A.Monic) (hb : B.degree < A.degree)
    (a d : ℚ) (hu : padicNorm q a = 1) (hd : d ≠ 0) (hs : padicNorm q d < 1)
    (hA : ∀ i < A.natDegree, padicNorm q (A.coeff i) * padicNorm q d < 1)
    (hB : ∀ i < A.natDegree, padicNorm q (B.coeff i) * padicNorm q d < 1) :
    padicNorm q (d^(2*A.natDegree)*A.eval (a/d^2)) = 1 ∧
    padicNorm q (d^(2*A.natDegree)*B.eval (a/d^2)) ≤ 1 := by
  obtain ⟨r,t,e,hr,ht⟩ := den_split q A a d hu hd hs _ le_rfl hA
  obtain ⟨u,v,f,hu',hv⟩ := den_split q B a d hu hd hs _
    (natDegree_le_of_degree_le (hb.le.trans degree_le_natDegree)) hB
  rw [show A.coeff A.natDegree = 1 from ha,padicNorm.one] at ht
  rw [coeff_eq_zero_of_degree_lt (hb.trans_le degree_le_natDegree),padicNorm.zero] at hv
  rw [e,f,padicNorm.add_eq_max_of_ne (hr.trans_eq ht.symm).ne,ht,max_eq_right hr.le]
  exact ⟨rfl,padicNorm.nonarchimedean.trans (max_le hu'.le (by rw [hv]; norm_num))⟩

theorem cm_den_integral (A B : Polynomial ℚ) (ha : A.Monic) (hb : B.degree < A.degree)
    (hA : ∀ i, padicNorm q (A.coeff i) ≤ 1) (hB : ∀ i, padicNorm q (B.coeff i) ≤ 1)
    (a d : ℚ) (hu : padicNorm q a = 1) (hd : d ≠ 0) (hs : padicNorm q d < 1) :
    padicNorm q (d^(2*A.natDegree)*A.eval (a/d^2)) = 1 ∧
    padicNorm q (d^(2*A.natDegree)*B.eval (a/d^2)) ≤ 1 := by
  have aux (x : ℚ) (hx : x ≤ 1) : x * padicNorm q d < 1 :=
    (mul_le_of_le_one_left (padicNorm.nonneg _) hx).trans_lt hs
  exact den_both q A B ha hb a d hu hd hs (fun i _ => aux _ (hA i)) (fun i _ => aux _ (hB i))

theorem cm_den_bound (A B : Polynomial ℚ) (ha : A.Monic) (hb : B.degree < A.degree) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ a d : ℚ, padicNorm q a = 1 → d ≠ 0 → padicNorm q d < ε →
      padicNorm q (d^(2*A.natDegree)*A.eval (a/d^2)) = 1 ∧
      padicNorm q (d^(2*A.natDegree)*B.eval (a/d^2)) ≤ 1 := by
  let C := fun i => padicNorm q (A.coeff i) + padicNorm q (B.coeff i)
  let M := 1 + ∑ i ∈ range A.natDegree, C i
  have nn (i : ℕ) : 0 ≤ C i := add_nonneg (padicNorm.nonneg _) (padicNorm.nonneg _)
  have one : 1 ≤ M := le_add_of_nonneg_right (sum_nonneg fun i _ => nn i)
  have pos := zero_lt_one.trans_le one
  refine ⟨1/M,div_pos zero_lt_one pos,?_⟩
  intro a d hu hd hs
  have small := (lt_div_iff₀ pos).mp hs
  have aux (x : ℚ) (hx : x ≤ M) : x * padicNorm q d < 1 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hx (padicNorm.nonneg _)).trans_lt small
  have bd (i : ℕ) (hi : i < A.natDegree) : C i ≤ M :=
    (single_le_sum (f := C) (fun j _ => nn j) (mem_range.mpr hi)).trans
      (le_add_of_nonneg_left zero_le_one)
  exact den_both q A B ha hb a d hu hd (by simpa using aux 1 one)
    (fun i hi => aux _ ((le_add_of_nonneg_right (padicNorm.nonneg _)).trans (bd i hi)))
    (fun i hi => aux _ ((le_add_of_nonneg_left (padicNorm.nonneg _)).trans (bd i hi)))

end Q484.Signed
