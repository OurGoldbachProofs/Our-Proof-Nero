import Q473Plus.DualRange

namespace Q473Plus

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {p : ℕ}

theorem quotient_level_lift (f : X →+ Y) (sur : Function.Surjective f)
    (kill : ∀ x ∈ f.ker, p • x = 0) (n : ℕ) (y : Y) :
    p^n • y = 0 ↔ ∃ x : X, p^(n+1) • x = 0 ∧ p^n • x ∈ f.ker ∧ f x = y := by
  constructor
  · intro h
    obtain ⟨x,rfl⟩ := sur y
    have hx : p^n • x ∈ f.ker := by
      rw [AddMonoidHom.mem_ker,map_nsmul,h]
    exact ⟨x,by rw [pow_succ',mul_smul,kill _ hx],hx,rfl⟩
  · rintro ⟨x,_,hx,rfl⟩
    rw [← map_nsmul]
    exact hx

theorem quotient_boundary (f : X →+ Y) (kill : ∀ x ∈ f.ker, p • x = 0)
    (n : ℕ) (hn : 0 < n) (x z : X) (h : f x = f z) :
    p^n • x = p^n • z := by
  have hz : x - z ∈ f.ker := by rw [AddMonoidHom.mem_ker,map_sub,h,sub_self]
  apply sub_eq_zero.mp
  rw [← smul_sub,← Nat.sub_add_cancel hn,pow_succ,mul_smul,kill _ hz,smul_zero]

end Q473Plus
