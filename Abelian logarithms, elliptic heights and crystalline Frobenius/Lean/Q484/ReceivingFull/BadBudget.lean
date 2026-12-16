import Mathlib

namespace Q484.ReceivingFull
open scoped Classical

variable {G T W D K : Type} [AddGroup G] [Fintype G] [Fintype T] [Nonempty T]
    {q n c₀ b₀ bad : ℕ}

/-- Average the torsion-translate count over the whole grid. Right
translations and the shear both permute the grid. -/
theorem bad_translate_count (embed : T → G) (accept : G → Prop) (Φ : Equiv.Perm G)
    (ha : ∀ x, (Finset.univ.filter fun t => ¬ accept (x + embed t)).card * q ≤ Fintype.card T) :
    (Finset.univ.filter fun y => ¬ accept (Φ y)).card * q ≤ Fintype.card G := by
  let f : G → ℕ := fun y => if ¬ accept y then 1 else 0
  have ht (x : G) : (∑ t, f (x + embed t)) * q ≤ Fintype.card T := by
    unfold f
    rw [← Finset.sum_filter]
    simpa using ha x
  have he : (Finset.univ.filter fun y => ¬ accept (Φ y)).card = ∑ y, f y := by
    rw [← Equiv.sum_comp Φ f]
    unfold f
    rw [← Finset.sum_filter]
    simp
  rw [he]
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := T))
  calc
    _ = (∑ _t : T, ∑ y, f y) * q := by simp [mul_comm, mul_assoc, mul_left_comm]
    _ = (∑ t : T, ∑ x, f (x + embed t)) * q := by
      congr 1
      exact Finset.sum_congr rfl fun t _ => (Equiv.sum_comp (Equiv.addRight (embed t)) f).symm
    _ = ∑ x : G, (∑ t, f (x + embed t)) * q := by rw [Finset.sum_comm, Finset.sum_mul]
    _ ≤ ∑ _x : G, Fintype.card T := Finset.sum_le_sum fun x _ => ht x
    _ = _ := by simp

variable [Fintype D] [DecidableEq D] [DecidableEq G] [Field K]

/-- A preassigned allowance works for every shear and receiving place. -/
theorem bad_rows_budget (embed : T → G) (accept : G → Prop) (Φ : Equiv.Perm G)
    (U₀ : Matrix (D × G) (D × G) K) (hq : 0 < q)
    (ha : ∀ x, (Finset.univ.filter fun t => ¬ accept (x + embed t)).card * q ≤ Fintype.card T)
    (hb : Fintype.card G / q * Fintype.card D + (1 - U₀).rank ≤ bad) :
    (Finset.univ.filter fun y => ¬ accept (Φ y)).card * Fintype.card D + (1 - U₀).rank ≤ bad :=
  (Nat.add_le_add_right (Nat.mul_le_mul_right _
    ((Nat.le_div_iff_mul_le hq).mpr (bad_translate_count embed accept Φ ha))) _).trans hb

theorem bad_common_budget (embed : T → G) (accept : W → G → Prop) (Φ : W → Equiv.Perm G)
    (U₀ : Matrix (D × G) (D × G) K) (hq : 0 < q) (hn : n ≤ q)
    (ha : ∀ w x, (Finset.univ.filter fun t => ¬ accept w (x + embed t)).card * q ≤ Fintype.card T)
    (hr : (1 - U₀).rank * n ≤ Fintype.card (D × G) * c₀) (hc : 1 + c₀ ≤ b₀) :
    ∃ bad : ℕ, (∀ w, (Finset.univ.filter fun y => ¬ accept w (Φ w y)).card * Fintype.card D +
        (1 - U₀).rank ≤ bad) ∧ bad * n ≤ Fintype.card (D × G) * b₀ := by
  refine ⟨Fintype.card G / q * Fintype.card D + (1 - U₀).rank,
    fun w => bad_rows_budget embed (accept w) (Φ w) U₀ hq (ha w) le_rfl, ?_⟩
  have h : Fintype.card G / q * Fintype.card D * n ≤ Fintype.card (D × G) := by
    rw [Fintype.card_prod, mul_comm _ (Fintype.card D), mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ hn).trans (Nat.div_mul_le_self _ _))
  rw [add_mul]
  refine (Nat.add_le_add h hr).trans ?_
  simpa only [mul_add, mul_one] using Nat.mul_le_mul_left (Fintype.card (D × G)) hc

/-- Package the two rank bounds in the form used by the node exclusion. -/
theorem bad_lift_budget {J : Type} (embed : T → G) (accept : W → G → Prop)
    (Φ : W → Equiv.Perm G) (U₀ corr : Matrix (D × G) (D × G) K)
    (lift : W → J → Matrix (D × G) (D × G) K) (hq : 0 < q) (hn : n ≤ q)
    (ha : ∀ w x, (Finset.univ.filter fun t => ¬ accept w (x + embed t)).card * q ≤ Fintype.card T)
    (hr : (1 - U₀).rank * n ≤ Fintype.card (D × G) * c₀) (hc : 1 + c₀ ≤ b₀)
    (hl : ∀ w j, (lift w j).rank ≤
      (Finset.univ.filter fun y => ¬ accept w (Φ w y)).card * Fintype.card D +
        (1 - U₀).rank + (1 - corr).rank) :
    ∃ bad : ℕ, (∀ w j, (lift w j).rank ≤ bad + (1 - corr).rank) ∧
      bad * n ≤ Fintype.card (D × G) * b₀ := by
  obtain ⟨b,hb,hs⟩ := bad_common_budget embed accept Φ U₀ hq hn ha hr hc
  exact ⟨b,fun w j => (hl w j).trans (Nat.add_le_add_right (hb w) _),hs⟩

end Q484.ReceivingFull
