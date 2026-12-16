import Mathlib

namespace Q484.Stopping

/-- Divisibility and positivity for the common sampling modulus. -/
theorem sampling_modulus (pool : Finset ℕ) (q w k : ℕ)
    (hp : ∀ l ∈ pool, Nat.Prime l) (hq : q.Prime) (hw : 0 < w) (hk : 0 < k) :
    0 < (q * (∏ l ∈ pool, l)^w)^k ∧
    q ∣ (q * (∏ l ∈ pool, l)^w)^k ∧
    (∀ l : ↥pool, l.val ∣ (q * (∏ l ∈ pool, l)^w)^k) ∧
    q ≤ q * (∏ l ∈ pool, l)^w := by
  have hpos : 0 < (∏ l ∈ pool, l)^w :=
    pow_pos (Finset.prod_pos (fun l hl => (hp l hl).pos)) w
  refine ⟨pow_pos (Nat.mul_pos hq.pos hpos) k,
    dvd_pow (dvd_mul_right q _) hk.ne', ?_, Nat.le_mul_of_pos_right q hpos⟩
  intro l
  have hd : l.val ∣ ∏ i ∈ pool, i := Finset.dvd_prod_of_mem (fun i => i) l.property
  exact dvd_pow (dvd_mul_of_dvd_right (dvd_pow hd hw.ne') q) hk.ne'

end Q484.Stopping
