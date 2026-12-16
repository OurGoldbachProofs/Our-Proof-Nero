import Mathlib

namespace Q484.Tensor

/- Rectangular compression, lines 576–591. Padding a final rectangle
   and avoiding all bad pairs by counting on a discrete perturbation grid. -/

theorem padded_box_bounds (d Q : ℕ) (hQ : 0 < Q) :
    d ≤ Q * ((d + Q - 1) / Q) ∧ Q * ((d + Q - 1) / Q) < d + Q := by
  have h := Nat.mod_add_div (d + Q - 1) Q
  have hlt := Nat.mod_lt (d + Q - 1) hQ
  omega

/-- A grid line with spacing at least twice the forbidden radius. -/
theorem bad_fiber_unique {n : ℕ} {i j : Fin n} {a c ε : ℝ}
    (ha : 2 * ε ≤ |a|)
    (hi : |c + a * (i.val : ℝ)| < ε)
    (hj : |c + a * (j.val : ℝ)| < ε) : i = j := by
  by_contra hne
  have hdist : (1 : ℝ) ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e => hne (Fin.ext e)) with h | h
    · have h' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      linarith [neg_le_abs ((i.val : ℝ) - (j.val : ℝ))]
    · have h' : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      linarith [le_abs_self ((i.val : ℝ) - (j.val : ℝ))]
  have hlower : 2 * ε ≤ |a * ((i.val : ℝ) - (j.val : ℝ))| := by
    rw [abs_mul]
    exact ha.trans (le_mul_of_one_le_right (abs_nonneg _) hdist)
  rw [show a * ((i.val : ℝ) - (j.val : ℝ)) =
      (c + a * (i.val : ℝ)) - (c + a * (j.val : ℝ)) by ring] at hlower
  rw [sub_eq_add_neg] at hlower
  have hsum := hlower.trans (abs_add_le _ _)
  rw [abs_neg] at hsum
  linarith

/-- For each pair choose a coordinate on which the two frequencies differ.
    The first projection records all the other coordinates in that chart. -/
theorem exists_good_grid {G P F : Type*} [Fintype G] [Fintype P] [Fintype F]
    [Nonempty F] {n : ℕ} (hn : Fintype.card P < n)
    (size : Fintype.card G = Fintype.card F * n)
    (chart : P → G ≃ F × Fin n) (bad : P → G → Prop)
    (unique : ∀ p x y, bad p x → bad p y →
      (chart p x).1 = (chart p y).1 → (chart p x).2 = (chart p y).2) :
    ∃ x, ∀ p, ¬ bad p x := by
  classical
  by_contra! hall
  choose p hp using hall
  let tag : G → F × P := fun x => ((chart (p x) x).1, p x)
  have hinj : Function.Injective tag := by
    intro x y h
    have ep : p x = p y := congrArg Prod.snd h
    have ef := congrArg (fun z : F × P => z.1) h
    change (chart (p x) x).1 = (chart (p y) y).1 at ef
    have hx := hp x
    rw [ep] at ef hx
    exact (chart (p y)).injective (Prod.ext ef (unique _ _ _ hx (hp y) ef))
  have hle := Fintype.card_le_of_injective tag hinj
  rw [size, Fintype.card_prod] at hle
  exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left hn Fintype.card_pos)) hle

end Q484.Tensor
