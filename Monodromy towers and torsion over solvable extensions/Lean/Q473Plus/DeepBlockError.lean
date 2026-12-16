import Q473Plus.BlockError

namespace Q473Plus
open Q473Plus.Exact.Words

variable {p n : ℕ} [Fact p.Prime]

theorem deep_block_error (t : ℕ) (hn : 3 ≤ n) (hs : 0 < t % n)
    (L : AddSubgroup ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    (deep : ∀ z, p • z ∈ L)
    (e : (Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) :
    p^(t/n+2) • e ∈ matrixImages (weightSL (p : ℤ_[p]) n t) L := by
  rw [show t/n+2 = (t/n+1)+1 by omega,pow_succ',mul_smul]
  apply block_error_absorbed t hn hs L deep
  have factor (a : ℕ) (ha : a ≤ t/n+1) (z : ℤ_[p]) :
      ∃ w : ℤ_[p], (p : ℤ_[p])^a * w = p^(t/n+1) • z := by
    refine ⟨(p : ℤ_[p])^(t/n+1-a) * z,?_⟩
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le ha,nsmul_eq_mul,Nat.cast_pow]
  have row (i : Fin n) := factor (rowDepth (t/n) n (t%n) i.val)
    (by unfold rowDepth; split <;> omega) (e.1 i)
  have col (i : Fin n) := factor (colDepth (t/n) (t%n) i.val)
    (by unfold colDepth; split <;> omega) (e.2 i)
  choose a ha using row
  choose b hb using col
  exact ⟨(a,b),Prod.ext (funext ha) (funext hb)⟩

end Q473Plus
