import Q484.Crystal.PDDual

namespace Q484.Crystal
open TrivSqZeroExt Finset

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  [Module Aᵐᵒᵖ M] [IsCentralScalar A M] {I : Ideal A} (h : DividedPowers I)

def splitIdeal (I : Ideal A) (M : Type*) [AddCommGroup M] [Module A M]
    [Module Aᵐᵒᵖ M] [IsCentralScalar A M] : Ideal (TrivSqZeroExt A M) :=
  I.comap (fstHom A A M).toRingHom

def splitD (n : ℕ) (x : TrivSqZeroExt A M) : TrivSqZeroExt A M :=
  ⟨h.dpow n x.fst, match n with
    | 0 => 0
    | j+1 => h.dpow j x.fst • x.snd⟩

theorem splitD_add (n : ℕ) (x y : TrivSqZeroExt A M) (hx : x.fst ∈ I) (hy : y.fst ∈ I) :
    splitD h n (x+y) = ∑ i ∈ range (n+1), splitD h i x * splitD h (n-i) y := by
  apply TrivSqZeroExt.ext
  · change h.dpow n (x.fst+y.fst) = (fstHom A A M) _
    rw [map_sum,h.dpow_add' hx hy]
    rfl
  · cases n with
    | zero =>
      rw [sum_range_one,snd_mul]
      simp [splitD]
    | succ n =>
      change h.dpow n (x.fst+y.fst) • (x.snd+y.snd) = _
      rw [h.dpow_add' hx hy, smul_add, sum_smul, sum_smul]
      simp only [snd_sum,snd_mul,op_smul_eq_smul,sum_add_distrib]
      rw [add_comm]
      congr 1
      · conv_rhs => rw [sum_range_succ]
        simp only [Nat.sub_self,show (splitD h 0 y).snd = 0 from rfl,smul_zero,add_zero]
        apply sum_congr rfl
        intro i hi
        have := mem_range.mp hi
        rw [show n+1-i = n-i+1 by omega,← smul_smul]
        rfl
      · conv_rhs => rw [sum_range_succ']
        simp only [Nat.succ_sub_succ_eq_sub,show (splitD h 0 x).snd = 0 from rfl,smul_zero,add_zero]
        apply sum_congr rfl
        intro i _
        rw [mul_comm,← smul_smul]
        rfl

theorem splitD_comp (m n : ℕ) (x : TrivSqZeroExt A M) (hn : n ≠ 0) (hx : x.fst ∈ I) :
    splitD h m (splitD h n x) = (Nat.uniformBell m n : TrivSqZeroExt A M) * splitD h (m*n) x := by
  apply TrivSqZeroExt.ext
  · rw [fst_mul,fst_natCast]
    exact h.dpow_comp hn hx
  · rw [snd_mul, fst_natCast,snd_natCast,smul_zero,add_zero]
    cases m with
    | zero => simp [splitD]
    | succ m =>
      cases n with
      | zero => contradiction
      | succ n =>
        rw [Nat.uniformBell_succ_left,Nat.succ_mul,
          show m*(n+1)+(n+1)-1 = m*(n+1)+n by omega, Nat.add_sub_cancel]
        change h.dpow m (h.dpow (n+1) x.fst) • h.dpow n x.fst • x.snd =
          _ • h.dpow (m*(n+1)+n) x.fst • x.snd
        rw [smul_smul,smul_smul,h.dpow_comp hn hx,mul_assoc,
          mul_comm (h.dpow (m*(n+1)) x.fst),h.mul_dpow hx,Nat.cast_mul,
          add_comm n (m*(n+1))]
        module

theorem splitD_mul (n : ℕ) (a x : TrivSqZeroExt A M) (hx : x.fst ∈ I) :
    splitD h n (a*x) = a^n * splitD h n x := by
  apply TrivSqZeroExt.ext
  · rw [fst_mul,fst_pow]
    exact h.dpow_mul hx
  · cases n with
    | zero => rw [pow_zero,one_mul]; rfl
    | succ n =>
      rw [snd_mul, fst_pow, snd_pow, op_smul_eq_smul]
      change h.dpow n (a.fst*x.fst) • (a*x).snd =
        a.fst^(n+1) • h.dpow n x.fst • x.snd +
          h.dpow (n+1) x.fst • (n+1) • a.fst^n • a.snd
      have hm := h.mul_dpow (m := 1) (n := n) hx
      rw [h.dpow_one hx,Nat.add_comm 1 n,Nat.choose_one_right] at hm
      rw [h.dpow_mul hx,snd_mul,op_smul_eq_smul,smul_add,← Nat.cast_smul_eq_nsmul A,
        pow_succ]
      congr 1
      · module
      · rw [smul_smul (h.dpow (n+1) x.fst),mul_comm (h.dpow (n+1) x.fst),← hm]
        module

theorem splitD_product (m n : ℕ) (x : TrivSqZeroExt A M) (hx : x.fst ∈ I) :
    splitD h m x * splitD h n x = ((m+n).choose m : TrivSqZeroExt A M) * splitD h (m+n) x := by
  have z : splitD h 0 x = 1 := by
    apply TrivSqZeroExt.ext
    · exact h.dpow_zero hx
    · rfl
  cases m with
  | zero => simp [z]
  | succ m =>
    cases n with
    | zero => simp [z]
    | succ n =>
      apply TrivSqZeroExt.ext
      · rw [fst_mul,fst_mul,fst_natCast]
        exact h.mul_dpow hx
      · rw [snd_mul,snd_mul,fst_natCast,snd_natCast,smul_zero,add_zero,op_smul_eq_smul]
        change h.dpow (m+1) x.fst • h.dpow n x.fst • x.snd +
          h.dpow (n+1) x.fst • h.dpow m x.fst • x.snd =
          _ • h.dpow (m+1+n) x.fst • x.snd
        rw [smul_smul,smul_smul,smul_smul,mul_comm (h.dpow (n+1) x.fst),
          h.mul_dpow hx,h.mul_dpow hx,show m+(n+1) = m+1+n by omega,
          show (m+1+(n+1)).choose (m+1) = (m+1+n).choose m + (m+1+n).choose (m+1)
            from Nat.choose_succ_succ (m+1+n) m,Nat.cast_add,add_mul,add_smul,add_comm]

def splitPD (M : Type*) [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M]
    [IsCentralScalar A M] : DividedPowers (splitIdeal I M) where
  dpow := splitD h
  dpow_null := by
    intro n x hx
    change x.fst ∉ I at hx
    cases n <;> apply TrivSqZeroExt.ext <;> simp [splitD,h.dpow_null hx]
  dpow_zero := by
    intro x hx
    apply TrivSqZeroExt.ext
    · exact h.dpow_zero (show x.fst ∈ I from hx)
    · rfl
  dpow_one := by
    intro x hx
    change x.fst ∈ I at hx
    apply TrivSqZeroExt.ext
    · exact h.dpow_one hx
    · exact (congrArg (fun r : A => r • x.snd) (h.dpow_zero hx)).trans (one_smul _ _)
  dpow_mem := by
    intro n x hn hx
    exact h.dpow_mem hn (show x.fst ∈ I from hx)
  dpow_add := by
    intro n x y hx hy
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i j => splitD h i x * splitD h j y)]
    exact splitD_add h n x y hx hy
  dpow_mul := fun {n} a {x} hx => splitD_mul h n a x hx
  mul_dpow := by intro m n x hx; exact splitD_product h m n x hx
  dpow_comp := by intro m n x hn hx; exact splitD_comp h m n x hn hx

theorem splitPD_high (m : M) (n : ℕ) (hn : 2 ≤ n) :
    (splitPD h M).dpow n (inr m) = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    apply TrivSqZeroExt.ext
    · exact h.dpow_eval_zero (Nat.succ_ne_zero n)
    · change h.dpow n 0 • m = 0
      rw [h.dpow_eval_zero (by omega),zero_smul]

theorem splitPD_fst : (splitPD h M).IsDPMorphism h (fstHom A A M).toRingHom := by
  exact ⟨Ideal.map_le_iff_le_comap.mpr le_rfl,fun _ _ => rfl⟩

end Q484.Crystal
