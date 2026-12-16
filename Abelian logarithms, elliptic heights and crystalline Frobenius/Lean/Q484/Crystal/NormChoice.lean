import Q484.Crystal.Lift
import Q484.Crystal.NormProgression

namespace Q484.Crystal

theorem norm_choice {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (t n : ℤ) (x y : k) (ht : x+y = (t : k)) (hn : x*y = (n : k))
    (h : t^2 < 4*n) :
    ∃ m : ℤ, 0 < m^2+t*m+n ∧ (∀ b : ℤ, b^2 ≠ m^2+t*m+n) ∧
      ((↑(m^2+t*m+n) : k) ≠ 0 ∨ (p = 2 ∧ x+(m : k) = 0 ∧ y+(m : k) = 1)) := by
  obtain ⟨r,hr⟩ := lift_tangent_choice _ _ _ _ ht hn
  obtain ⟨m,hm,hpos,hns,hdeg⟩ := norm_progression p t n r h
  refine ⟨m,hpos,hns,?_⟩
  rcases hr with hgood | ⟨h₂,_,hx,hy⟩
  · left
    have he := modEq_tangent_shift p hdeg (0 : k)
    rw [zero_add,zero_add] at he
    rw [he]
    push_cast
    exact hgood
  · have hdiv : p ∣ 2 := (CharP.cast_eq_zero_iff k p 2).mp (by simpa using h₂)
    exact Or.inr ⟨(Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hdiv,
      (modEq_tangent_shift p hm x).trans hx,(modEq_tangent_shift p hm y).trans hy⟩

theorem norm_discriminant {O : Type*} [Ring O] (α : O) (t n : ℤ)
    (deg : O → ℤ) (pos : ∀ x, x ≠ 0 → 0 < deg x)
    (formula : ∀ a b : ℤ, deg ((a : O)*α + (b : O)) = a^2*n + a*b*t + b^2)
    (irr : (2 : O)*α ≠ (t : O)) : t^2 < 4*n := by
  have h := pos (((2 : ℤ) : O)*α + ((-t : ℤ) : O)) (by
    push_cast
    rw [← sub_eq_add_neg]
    exact sub_ne_zero.mpr irr)
  rw [formula] at h
  nlinarith

end Q484.Crystal
