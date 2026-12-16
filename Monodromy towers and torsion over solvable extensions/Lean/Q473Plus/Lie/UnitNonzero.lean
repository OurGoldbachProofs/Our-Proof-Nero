import Q473Plus.Lie.Multiplicity
namespace Q473Plus.Lie.Nearby
open Matrix
variable {F I J : Type} [Field F] [Fintype I] [DecidableEq I] {d m : J → ℕ}

theorem unit_nonzero (e : (Σ i, Fin (m i) × Fin (d i)) ≃ I)
    (P Q : Matrix I I F) (inv : Q * P = 1) (i : J) (a : Fin (d i))
    (D : Matrix I I F) (hn : D ≠ 0) (eq : P * D * Q = blockUnit e F i a a) :
    0 < m i := by
  by_contra h
  have empty : IsEmpty (Fin (m i)) := ⟨fun k => by have := k.isLt; omega⟩
  have hz : blockUnit e F i a a = 0 := by
    letI := empty
    simp [blockUnit]
  have he := congrArg (fun X : Matrix I I F => Q * X * P) (eq.trans hz)
  change Q * (P * D * Q) * P = Q * 0 * P at he
  rw [← Matrix.mul_assoc Q,← Matrix.mul_assoc Q,inv,one_mul,
    Matrix.mul_assoc D Q P,inv,mul_one,mul_zero,zero_mul] at he
  exact hn he
end Q473Plus.Lie.Nearby
