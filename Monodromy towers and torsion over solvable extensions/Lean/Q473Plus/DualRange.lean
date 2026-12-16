import Q473Plus.PullbackRange

namespace Q473Plus

variable {p : ℕ} [Fact p.Prime] {I J V W : Type*} [AddCommGroup V] [AddCommGroup W]

theorem dual_range_mod_p
    (pull : (J → ℤ_[p]) →+ (I → ℤ_[p])) (back : (I → ℤ_[p]) →+ (J → ℤ_[p]))
    (comp : ∀ x, pull (back x) = p • x)
    (f : V →+ W) (u : W →+ V) (fu : ∀ w, f (u w) = 0)
    (eval : (I → ℤ_[p]) → V → ZMod p) (pair : (J → ℤ_[p]) → W → ZMod p)
    (natural : ∀ y v, eval (pull y) v = pair y (f v))
    (zero : ∀ y, pair y 0 = 0)
    (basis : J → W)
    (compat : ∀ x j, PadicInt.toZMod (back x j) = eval x (u (basis j)))
    (x : I → ℤ_[p]) :
    x ∈ pull.range ↔ ∀ v ∈ f.ker, eval x v = 0 := by
  refine pullback_range pull back comp ?cancel f.ker eval ?_ ?_ x
  rotate_left
  · intro y v hv
    rw [natural,show f v = 0 from hv,zero]
  · intro z hz
    have hd (j : J) : (p : ℤ_[p]) ∣ back z j := by
      have h := (compat z j).trans (hz _ (fu _))
      rwa [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
        Ideal.mem_span_singleton] at h
    choose y hy using hd
    exact ⟨y,funext fun j => by rw [hy,Pi.smul_apply,nsmul_eq_mul]⟩
  case cancel =>
    intro a b h
    funext i
    have hi := congrFun h i
    simp only [Pi.smul_apply,nsmul_eq_mul] at hi
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hi

end Q473Plus


