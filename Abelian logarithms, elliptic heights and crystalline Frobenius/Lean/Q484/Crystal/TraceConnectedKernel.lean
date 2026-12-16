import Q484.Crystal.TraceDualTwo

namespace Q484.Crystal

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

theorem trace_two_injective (β : AddMonoid.End H)
    (two : ∀ x : H, (2 : ℕ) • x = 0 → β x = x)
    (a : ℕ) (x : H) (torsion : (2^a : ℕ) • x = 0) (kill : β x = 0) : x = 0 := by
  induction a generalizing x with
  | zero => simpa using torsion
  | succ a ih =>
    rw [pow_succ,mul_smul] at torsion
    have ht := ih ((2 : ℕ) • x) torsion (by rw [map_nsmul,kill,smul_zero])
    exact (two x ht).symm.trans kill

/-- Equality of the two subfunctors on Artin-local test points. -/
theorem trace_connected_kernel (red : G →+ H) (β δ : AddMonoid.End G)
    (b d : AddMonoid.End H) (t : ℤ) (sum : b + d = (t : AddMonoid.End H))
    (odd : Odd t) [Finite d.ker] (even : Even (Nat.card d.ker))
    [Finite {x : H // (2 : ℕ) • x = 0}]
    (small : Nat.card {x : H // (2 : ℕ) • x = 0} ≤ 2)
    (compat : ∀ x, red (β x) = b (red x))
    (formal : ∀ x, red x = 0 → δ x = 0 → x = 0)
    (a m : ℕ) (degree : ∀ x, δ (β x) = (2^a*m : ℕ) • x)
    (x : G) (torsion : (2^a : ℕ) • x = 0) : β x = 0 ↔ red x = 0 := by
  constructor
  · intro hx
    apply trace_two_injective b (trace_dual_two b d t sum odd even small) a
    · rw [← map_nsmul,torsion,map_zero]
    · exact (compat x).symm.trans (by rw [hx,map_zero])
  · intro hx
    apply formal
    · rw [compat,hx,map_zero]
    · rw [degree,Nat.mul_comm,mul_smul,torsion,smul_zero]

end Q484.Crystal
