import Q473Plus.QuotientLevel

namespace Q473Plus

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {p : ℕ}

def quotientTate (f : X →+ Y) (p : ℕ) : AddSubgroup (ℕ → X) where
  carrier := {a | a 0 = 0 ∧ (∀ i, p • a (i+1) = a i) ∧ f (a 1) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha,h,u⟩ ⟨hb,k,v⟩
    refine ⟨?_,fun i => ?_,?_⟩ <;> simp [ha,hb,h,k,u,v,smul_add]
  neg_mem' := by
    rintro a ⟨ha,h,u⟩
    refine ⟨?_,fun i => ?_,?_⟩ <;> simp [ha,h,u]

theorem tate_step {f : X →+ Y} (a : quotientTate f p) (n i : ℕ) :
    p^n • a.val (i+n) = a.val i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_smul,← Nat.add_assoc,a.property.2.1,ih]

theorem tate_kernel {f : X →+ Y} (kill : ∀ x ∈ f.ker, p • x = 0)
    (a : quotientTate f p) (n : ℕ) :
    f (a.val (n+1)) = 0 ↔ ∃ b : quotientTate f p, a = p^n • b := by
  constructor
  · intro h
    have hn : a.val n = 0 := (a.property.2.1 n).symm.trans (kill _ h)
    let b : quotientTate f p := ⟨fun i => a.val (i+n),by
      refine ⟨by simpa using hn,?_,by simpa [Nat.add_comm] using h⟩
      intro i
      change p • a.val (i+1+n) = a.val (i+n)
      rw [Nat.add_right_comm]
      exact a.property.2.1 _⟩
    refine ⟨b,Subtype.ext (funext fun i => ?_)⟩
    exact (tate_step a n i).symm
  · rintro ⟨b,rfl⟩
    change f (p^n • b.val (n+1)) = 0
    rw [Nat.add_comm n 1,tate_step]
    exact b.property.2.2

end Q473Plus

