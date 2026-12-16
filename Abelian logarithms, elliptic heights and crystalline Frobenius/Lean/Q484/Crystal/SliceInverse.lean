import Mathlib

namespace Q484.Crystal
variable {A : Type*} [CommRing A]

private theorem slice_linear_mem (I : Ideal A)
    (L : (Fin 5 → A) ≃ₗ[A] (Fin 5 → A)) (x : Fin 5 → A)
    (hx : ∀ i, x i ∈ I) (i : Fin 5) : L x i ∈ I := by
  have ex : x = ∑ j : Fin 5, x j • (Pi.single j (1 : A) : Fin 5 → A) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [ex, map_sum, Finset.sum_apply]
  apply I.sum_mem
  intro j _
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  exact I.mul_mem_right _ (hx j)

/-- Adic inversion of a five-dimensional slice. Only the action of the
linear equivalence on the successive graded pieces enters the estimate. -/
theorem slice_inverse (I : Ideal A) [IsAdicComplete I A]
    (H : (Fin 5 → A) → Fin 5 → A) (L : (Fin 5 → A) ≃ₗ[A] (Fin 5 → A))
    (linear : ∀ n : ℕ, 0 < n → ∀ x y : Fin 5 → A,
      (∀ i, x i ∈ I) → (∀ i, y i ∈ I) → (∀ i, x i - y i ∈ I^n) →
      ∀ i, H x i - H y i - L (x-y) i ∈ I^(n+1))
    (y : Fin 5 → A) (hy : ∀ i, y i - H 0 i ∈ I) :
    ∃! z : Fin 5 → A, (∀ i, z i ∈ I) ∧ H z = y := by
  let G := fun x : Fin 5 → A => x + L.symm (y - H x)
  have contract (n : ℕ) (hn : 0 < n) (x w : Fin 5 → A)
      (hx : ∀ i, x i ∈ I) (hw : ∀ i, w i ∈ I)
      (h : ∀ i, x i - w i ∈ I^n) (i : Fin 5) :
      G x i - G w i ∈ I^(n+1) := by
    have e : G x - G w = -L.symm (H x - H w - L (x-w)) := by
      simp only [G, map_sub, L.symm_apply_apply]
      abel
    change (G x - G w) i ∈ I^(n+1)
    rw [e, Pi.neg_apply]
    exact (I^(n+1)).neg_mem (slice_linear_mem _ _ _ (linear n hn x w hx hw h) i)
  have zero : ∀ i, G 0 i ∈ I := by
    intro i
    simp only [G, zero_add]
    exact slice_linear_mem I L.symm (y - H 0) hy i
  have stable (x : Fin 5 → A) (hx : ∀ i, x i ∈ I) (i : Fin 5) : G x i ∈ I := by
    have d := contract 1 (by decide) x 0 hx (fun _ => I.zero_mem)
      (by simpa using hx) i
    have d' : G x i - G 0 i ∈ I := Ideal.pow_le_self (by decide : 1+1 ≠ 0) d
    simpa using I.add_mem d' (zero i)
  let f : ℕ → Fin 5 → A := Nat.rec 0 (fun _ a => G a)
  have inside (n : ℕ) : ∀ i, f n i ∈ I := by
    induction n with
    | zero => exact fun _ => I.zero_mem
    | succ n ih => exact stable _ ih
  have cauchy (m n : ℕ) (hm : m ≤ n) (i : Fin 5) :
      f m i - f n i ∈ I^(m+1) := by
    induction m generalizing n i with
    | zero =>
      rw [pow_one]
      exact I.sub_mem (inside 0 i) (inside n i)
    | succ m ih =>
      cases n with
      | zero => omega
      | succ n =>
        exact contract (m+1) (Nat.succ_pos _) (f m) (f n)
          (inside m) (inside n) (ih n (Nat.le_of_succ_le_succ hm)) i
  have limit (i : Fin 5) : ∃ z : A, ∀ n : ℕ, f n i - z ∈ I^n := by
    obtain ⟨z,hz⟩ := IsPrecomplete.prec' (I := I) (fun n => f n i) (by
      intro m n hm
      have d : f m i - f n i ∈ I^m := Ideal.pow_le_pow_right m.le_succ (cauchy m n hm i)
      simpa [SModEq.sub_mem] using d)
    exact ⟨z,fun n => by simpa [SModEq.sub_mem] using hz n⟩
  choose z hz using limit
  have inz (i : Fin 5) : z i ∈ I := by
    have d := hz i 1
    rw [pow_one] at d
    simpa using I.sub_mem (inside 1 i) d
  have fixed : G z = z := by
    apply IsHausdorff.funext' I
    intro n i
    apply Ideal.Quotient.eq.mpr
    cases n with
    | zero => simp
    | succ n =>
      have d := contract (n+1) (Nat.succ_pos _) (f (n+1)) z
        (inside (n+1)) inz (fun j => hz j (n+1)) i
      have e : f (n+2) i - G z i ∈ I^(n+1) := Ideal.pow_le_pow_right (Nat.le_succ _) d
      have a : f (n+2) i - z i ∈ I^(n+1) :=
        Ideal.pow_le_pow_right (Nat.le_succ _) (hz i (n+2))
      simpa using (I^(n+1)).sub_mem a e
  have sol : H z = y := by
    have e : L.symm (y - H z) = 0 := add_left_cancel (fixed.trans (add_zero z).symm)
    exact (sub_eq_zero.mp (L.symm.injective (e.trans (map_zero L.symm).symm))).symm
  refine ⟨z,⟨inz,sol⟩,?_⟩
  rintro w ⟨hw,eq⟩
  have fw : G w = w := by simp [G, eq]
  apply IsHausdorff.funext' I
  intro n i
  apply Ideal.Quotient.eq.mpr
  suffices ∀ m : ℕ, ∀ j, w j - z j ∈ I^(m+1) from
    Ideal.pow_le_pow_right n.le_succ (this n i)
  intro m
  induction m with
  | zero => rw [pow_one]; exact fun j => I.sub_mem (hw j) (inz j)
  | succ m ih =>
    intro j
    simpa only [fw,fixed] using contract (m+1) (Nat.succ_pos _) w z hw inz ih j

end Q484.Crystal
