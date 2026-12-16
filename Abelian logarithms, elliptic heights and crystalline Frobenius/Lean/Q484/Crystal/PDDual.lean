import Q484.Crystal.PDNonlinearSmall

namespace Q484.Crystal
open TrivSqZeroExt Polynomial KaehlerDifferential
universe u
variable (A : Type u) [CommRing A]

def dualIdeal : Ideal (DualNumber A) := RingHom.ker (fstHom A A A).toRingHom

theorem dualIdeal_sq : dualIdeal A ^ 2 = ⊥ := by
  rw [sq, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  change x.fst = 0 at hx
  change y.fst = 0 at hy
  change x*y = 0
  ext <;> simp [hx,hy]

theorem squarePD {R : Type*} [CommRing R] (I : Ideal R) (sqI : I ^ 2 = ⊥) :
    ∃ h : DividedPowers I, ∀ x ∈ I, ∀ n : ℕ, 2 ≤ n → h.dpow n x = 0 := by
  classical
  have mul (x y : R) (hx : x ∈ I) (hy : y ∈ I) : x*y = 0 := by
    have he := Ideal.mul_mem_mul hx hy
    rw [← sq, sqI] at he
    exact he
  let d (n : ℕ) (x : R) := if x ∈ I then if n = 0 then 1 else if n = 1 then x else 0 else 0
  have high (x : R) (n : ℕ) (hn : 2 ≤ n) : d n x = 0 := by
    simp [d, show n ≠ 0 by omega, show n ≠ 1 by omega]
  have mem {n : ℕ} {x : R} (hn : n ≠ 0) (hx : x ∈ I) : d n x ∈ I := by
    by_cases h : n = 1
    · simp [d,h,hx]
    rw [high _ _ (by omega)]
    exact I.zero_mem
  refine ⟨{
    dpow := d
    dpow_null := by intro n x hx; simp [d,hx]
    dpow_zero := by intro x hx; simp [d,hx]
    dpow_one := by intro x hx; simp [d,hx]
    dpow_mem := mem
    dpow_add := by
      intro n x y hx hy
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i j => d i x * d j y)]
      by_cases hn : 2 ≤ n
      · rw [high _ _ hn]
        symm
        apply Finset.sum_eq_zero
        intro i hi
        by_cases hi0 : i = 0
        · rw [hi0,Nat.sub_zero,high _ _ hn,mul_zero]
        by_cases hj : n-i = 0
        · rw [high x i (by omega),zero_mul]
        exact mul _ _ (mem hi0 hx) (mem hj hy)
      interval_cases n <;> simp [d,hx,hy,I.add_mem hx hy,Finset.sum_range_succ,add_comm]
    dpow_mul := by
      intro n a x hx
      by_cases hn : 2 ≤ n
      · rw [high _ _ hn,high _ _ hn,mul_zero]
      interval_cases n <;> simp [d,hx,I.mul_mem_left a hx]
    mul_dpow := by
      intro m n x hx
      by_cases hm : m = 0
      · simp [hm,d,hx]
      by_cases hn : n = 0
      · simp [hn,d,hx]
      rw [mul _ _ (mem hm hx) (mem hn hx), high x (m+n) (by omega),mul_zero]
    dpow_comp := by
      intro m n x hn hx
      by_cases hm : 2 ≤ m
      · rw [high _ _ hm,high x (m*n) (hm.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn))),mul_zero]
      cases n with
      | zero => contradiction
      | succ j =>
        by_cases hj : j = 0
        · subst j
          interval_cases m <;> norm_num [d,hx,Nat.uniformBell]
          rw [show ({1} : Multiset ℕ).bell = 1 by decide, Nat.cast_one, one_mul]
        interval_cases m <;> simp [d,hx,hj,I.zero_mem,Nat.uniformBell]
    }, fun x _ n hn => high x n hn⟩

noncomputable def dualPD : DividedPowers (dualIdeal A) :=
  (squarePD _ (dualIdeal_sq A)).choose

theorem dualPD_high (m : A) (n : ℕ) (hn : 2 ≤ n) :
    (dualPD A).dpow n (inr m) = 0 := by
  exact (squarePD _ (dualIdeal_sq A)).choose_spec _ (show inr m ∈ dualIdeal A by rfl) n hn

theorem dualIntegral_small (y : DualNumber A) (m : A)
    (G : Ω[A[X]⁄A] →ₗ[A] DualNumber A)
    (dG : ∀ P, G (D A A[X] P) = aeval (y + inr m) P - aeval y P)
    (sG : ∀ (P : A[X]) w, G (P • w) = aeval y P * G w)
    (w : Ω[A[X]⁄A]) :
    lineIntegral (dualPD A) y (inr m) w = G w := by
  have e : y + inr m - y = inr m := add_sub_cancel_left _ _
  have hd : y + inr m - y ∈ dualIdeal A := by rw [e]; rfl
  have high : ∀ n : ℕ, 2 ≤ n → (dualPD A).dpow n (y + inr m - y) = 0 := by
    rw [e]
    exact dualPD_high A m
  simpa only [e] using lineIntegral_small (dualPD A) y _ hd high G dG sG w

end Q484.Crystal
