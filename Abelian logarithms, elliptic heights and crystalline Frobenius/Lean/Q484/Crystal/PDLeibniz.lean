import Mathlib

namespace Q484.Crystal
open Finset
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

theorem pdLeibniz_sum (d : Derivation R A A) (x y : A) (n : ℕ) :
    (d.toLinearMap ^ n) (x*y) = ∑ i ∈ range (n+1),
      n.choose i • ((d.toLinearMap ^ i) x * (d.toLinearMap ^ (n-i)) y) := by
  let f := d.toLinearMap
  have step (i j : ℕ) :
      f ((f ^ i) x * (f ^ j) y) =
        (f ^ i) x * (f ^ (j+1)) y + (f ^ (i+1)) x * (f ^ j) y := by
    rw [pow_succ' f j,pow_succ' f i,Module.End.mul_apply,Module.End.mul_apply]
    change d _ = _
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm ((f ^ j) y)]
    rfl
  change (f ^ n) (x*y) = ∑ i ∈ range (n+1), n.choose i • ((f ^ i) x * (f ^ (n-i)) y)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' f n,Module.End.mul_apply,ih,map_sum]
    simp only [map_nsmul,step,smul_add,sum_add_distrib]
    rw [sum_range_succ',sum_range_succ (fun i => n.choose i •
      ((f ^ (i+1)) x * (f ^ (n-i)) y)) n]
    conv_rhs => rw [sum_range_succ',sum_range_succ]
    simp only [Nat.choose_zero_right,Nat.choose_self,Nat.sub_self,Nat.sub_zero,
      Nat.succ_sub_succ_eq_sub,one_smul]
    have mid :
        (∑ i ∈ range n, n.choose (i+1) • ((f ^ (i+1)) x * (f ^ (n-(i+1)+1)) y)) +
        (∑ i ∈ range n, n.choose i • ((f ^ (i+1)) x * (f ^ (n-i)) y)) =
        ∑ i ∈ range n, (n+1).choose (i+1) • ((f ^ (i+1)) x * (f ^ (n-i)) y) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      rw [show n-(i+1)+1 = n-i by omega,Nat.choose_succ_succ,add_smul,add_comm]
    rw [← mid]
    abel

theorem pdLeibniz (p : ℕ) (hp : p.Prime) (d : Derivation R A A) (x y : A) :
    ∃ z : A, (d.toLinearMap ^ p) (x*y) =
      x * (d.toLinearMap ^ p) y + y * (d.toLinearMap ^ p) x + (p : A) * z := by
  rw [pdLeibniz_sum,sum_range_succ]
  have split : p = (p-1)+1 := (Nat.sub_add_cancel hp.pos).symm
  let f := fun i => p.choose i •
    ((d.toLinearMap ^ i) x * (d.toLinearMap ^ (p-i)) y)
  have e : ∑ i ∈ range p, f i = (∑ i ∈ range (p-1), f (i+1)) + f 0 := by
    conv_lhs => rw [split]
    rw [sum_range_succ']
  have hd : (p : A) ∣ ∑ i ∈ range (p-1), f (i+1) := by
    refine Finset.dvd_sum fun i hi => ?_
    have := mem_range.mp hi
    obtain ⟨k,hk⟩ := hp.dvd_choose_self (Nat.succ_ne_zero i) (show i+1 < p by omega)
    unfold f
    rw [hk,nsmul_eq_mul,Nat.cast_mul,mul_assoc]
    exact dvd_mul_right _ _
  obtain ⟨z,hz⟩ := hd
  refine ⟨z,?_⟩
  rw [e,hz]
  simp only [f,Nat.choose_zero_right,Nat.choose_self,Nat.sub_self,Nat.sub_zero,one_smul,
    pow_zero,Module.End.one_apply]
  ring

end Q484.Crystal
