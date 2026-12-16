import Mathlib

namespace Q484.Crystal

variable {O M : Type*} [Ring O] [AddCommGroup M]

/-- A generator suffices, independently of the order of the cyclic group. -/
theorem cyclic_action_scalar (act : O →+* AddMonoid.End M)
    (t : M) (ht : ∀ z : M, ∃ a : ℤ, a • t = z) (x : O) :
    ∃ m : ℤ, act (x - (m : O)) = 0 := by
  obtain ⟨m,hm⟩ := ht (act x t)
  refine ⟨m, ?_⟩
  rw [map_sub, map_intCast, sub_eq_zero]
  ext z
  obtain ⟨a,rfl⟩ := ht z
  rw [map_zsmul, map_zsmul]
  congr 1
  rw [← hm, ← zsmul_one m]
  rfl

private theorem scalar_step (p : ℕ) (act : O →+* AddMonoid.End M)
    (t : M) (ht : ∀ z : M, ∃ a : ℤ, a • t = z)
    (kill : ∀ u : O, act u = 0 → u ≠ 0 → ∃ y : O, u = p • y) (x : O) :
    ∃ (y : O) (m : ℤ), x = p • y + (m : O) := by
  obtain ⟨m,hm⟩ := cyclic_action_scalar act t ht x
  by_cases h : x - (m : O) = 0
  · exact ⟨0,m,by simpa using sub_eq_zero.mp h⟩
  obtain ⟨y,hy⟩ := kill _ hm h
  exact ⟨y,m,sub_eq_iff_eq_add.mp hy⟩

private theorem scalar_descent (p : ℕ) (hp : 1 < p)
    (step : ∀ x : O, ∃ (y : O) (m : ℤ), x = p • y + (m : O))
    (D : O → ℕ) (grow : ∀ (x : O) (m : ℤ), p * D x ≤ D (p • x + (m : O)))
    (zero : ∀ (x : O) (m : ℤ), D x = 0 → D (p • x + (m : O)) = 0)
    (x : O) : D x = 0 := by
  induction x using (measure D).wf.induction with
  | h x ih =>
    obtain ⟨y,m,rfl⟩ := step x
    apply zero
    by_contra hn
    exact hn (ih y (lt_of_lt_of_le (by
      simpa using Nat.mul_lt_mul_of_pos_right hp (Nat.pos_of_ne_zero hn)) (grow y m)))

theorem verschiebung_scalar_discriminant (p : ℕ) (hp : 1 < p)
    (act : O →+* AddMonoid.End M) (t : M) (ht : ∀ z : M, ∃ a : ℤ, a • t = z)
    (kill : ∀ u : O, act u = 0 → u ≠ 0 → ∃ y : O, u = p • y)
    (D : O → ℕ) (hz : ∀ x, D x = 0 ↔ ∃ m : ℤ, x = (m : O))
    (hd : ∀ (x : O) (m : ℤ), D (p • x + (m : O)) = p^2 * D x)
    (x : O) : ∃ m : ℤ, x = (m : O) := by
  apply (hz x).mp
  refine scalar_descent p hp (scalar_step p act t ht kill) D ?_ ?_ x
  · intro y m
    rw [hd, sq]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
  · intro y m hy
    rw [hd, hy, mul_zero]

/-- The quotient by integral scalars has no infinitely p-divisible element
when it is free over the integers. No rank bound or discriminant is used. -/
theorem verschiebung_scalar_free (p : ℕ) (hp : 1 < p)
    (act : O →+* AddMonoid.End M) (t : M) (ht : ∀ z : M, ∃ a : ℤ, a • t = z)
    (kill : ∀ u : O, act u = 0 → u ≠ 0 → ∃ y : O, u = p • y)
    [Module.Free ℤ (O ⧸ (Submodule.span ℤ ({1} : Set O)))]
    (x : O) : ∃ m : ℤ, x = (m : O) := by
  let U := Submodule.span ℤ ({1} : Set O)
  let b := Module.Free.chooseBasis ℤ (O ⧸ U)
  have hz : U.mkQ x = 0 := by
    apply b.repr.injective
    rw [map_zero]
    ext i
    let D := fun y : O => (b.repr (U.mkQ y) i).natAbs
    have hd (y : O) (m : ℤ) : D (p • y + (m : O)) = p * D y := by
      have hm : U.mkQ (m : O) = 0 := by
        apply (Submodule.Quotient.mk_eq_zero U).mpr
        exact Submodule.mem_span_singleton.mpr ⟨m,by simp⟩
      unfold D
      rw [map_add, hm, add_zero, map_nsmul, map_nsmul, Finsupp.smul_apply,
        nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
    have h := scalar_descent p hp (scalar_step p act t ht kill) D
      (fun y m => (hd y m).ge) (fun y m hy => by rw [hd,hy,mul_zero]) x
    exact Int.natAbs_eq_zero.mp h
  obtain ⟨m,hm⟩ := Submodule.mem_span_singleton.mp
    ((Submodule.Quotient.mk_eq_zero U).mp hz)
  exact ⟨m,by simpa using hm.symm⟩

/-- A diagonal coordinate of left multiplication retracts the scalar line. -/
theorem verschiebung_scalar (p : ℕ) (hp : 1 < p)
    (act : O →+* AddMonoid.End M) (t : M) (ht : ∀ z : M, ∃ a : ℤ, a • t = z)
    (kill : ∀ u : O, act u = 0 → u ≠ 0 → ∃ y : O, u = p • y)
    [Module.Free ℤ O] (x : O) : ∃ m : ℤ, x = (m : O) := by
  classical
  cases subsingleton_or_nontrivial O with
  | inl h => exact ⟨0,Subsingleton.elim _ _⟩
  | inr h =>
    let b := Module.Free.chooseBasis ℤ O
    let j := Classical.choice (inferInstance : Nonempty (Module.Free.ChooseBasisIndex ℤ O))
    let a := fun y : O => b.repr (y * b j) j
    have ha (y : O) (m : ℤ) : a (p • y + (m : O)) = p • a y + m := by
      unfold a
      rw [add_mul, smul_mul_assoc, ← zsmul_eq_mul, map_add, map_nsmul,
        map_zsmul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply]
      simp
    refine ⟨a x,sub_eq_zero.mp ?_⟩
    apply b.repr.injective
    rw [map_zero]
    ext i
    let D := fun y : O => (b.repr (y - (a y : O)) i).natAbs
    have hd (y : O) (m : ℤ) : D (p • y + (m : O)) = p * D y := by
      unfold D
      rw [ha, Int.cast_add, add_sub_add_right_eq_sub]
      have hc : ((p • a y : ℤ) : O) = p • (a y : O) := by simp [nsmul_eq_mul]
      rw [hc, ← smul_sub, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul,
        Int.natAbs_mul, Int.natAbs_natCast]
    have hz := scalar_descent p hp (scalar_step p act t ht kill) D
      (fun y m => (hd y m).ge) (fun y m hy => by rw [hd,hy,mul_zero]) x
    exact Int.natAbs_eq_zero.mp hz

end Q484.Crystal

