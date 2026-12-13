import Mathlib

namespace Gaps.Fixed

structure Layout {K : ℕ} (B : ℕ) (dec : Bool) (e : Fin K → ℕ) : Prop where
  inj : Function.Injective e
  earlier : ∀ i j : Fin K, i.val / B < j.val / B → e j < e i
  boundary : ∀ i j : Fin K, i < j → i.val / B = j.val / B →
    j.val / B < (j.val+1)/B → e i < e j
  internal : ∀ i j : Fin K, i < j → i.val / B = j.val / B →
    j.val / B = (j.val+1)/B → (if dec then e j < e i else e i < e j)

theorem exists_layout (K B : ℕ) (_hB : 0 < B) (dec : Bool) :
    ∃ e : Fin K → ℕ, Layout B dec e := by
  let digit (i : Fin K) := if i.val / B < (i.val + 1) / B then K
    else if dec then K - 1 - i.val else i.val
  let e (i : Fin K) := (K - i.val / B) * (K+1) + digit i
  have bound (i : Fin K) : digit i ≤ K := by
    unfold digit
    split_ifs <;> omega
  have earlier (i j : Fin K) (h : i.val / B < j.val / B) : e j < e i := by
    have hq := Nat.div_le_self j.val B
    have hm := Nat.mul_le_mul_right (K+1) (show K - j.val / B + 1 ≤ K - i.val / B by omega)
    rw [Nat.succ_mul] at hm
    have := bound j
    unfold e
    omega
  have left (i j : Fin K) (lt : i < j) (eq : i.val / B = j.val / B) :
      digit i = (if dec then K - 1 - i.val else i.val) := by
    have h : (i.val + 1) / B ≤ j.val / B :=
      Nat.div_le_div_right (show i.val + 1 ≤ j.val by omega)
    exact if_neg (by omega)
  have boundary (i j : Fin K) (lt : i < j) (eq : i.val / B = j.val / B)
      (h : j.val / B < (j.val+1)/B) : e i < e j := by
    have r : digit j = K := if_pos h
    unfold e
    rw [eq, left i j lt eq, r]
    split <;> omega
  have internal (i j : Fin K) (lt : i < j) (eq : i.val / B = j.val / B)
      (h : j.val / B = (j.val+1)/B) : (if dec then e j < e i else e i < e j) := by
    have r : digit j = (if dec then K - 1 - j.val else j.val) := if_neg (by omega)
    unfold e
    rw [eq, left i j lt eq, r]
    cases dec <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have ne (i j : Fin K) (lt : i < j) : e i ≠ e j := by
    rcases (Nat.div_le_div_right (show i.val ≤ j.val by omega) :
      i.val / B ≤ j.val / B).lt_or_eq with l | eq
    · exact (earlier i j l).ne'
    rcases (Nat.div_le_div_right (Nat.le_succ j.val) :
      j.val / B ≤ (j.val + 1) / B).lt_or_eq with b | u
    · exact (boundary i j lt eq b).ne
    have h := internal i j lt eq u
    split at h <;> omega
  refine ⟨e, ?_, earlier, boundary, internal⟩
  intro i j h
  rcases lt_trichotomy i j with l | eq | g
  · exact (ne i j l h).elim
  · exact eq
  · exact (ne j i g h.symm).elim

#print axioms exists_layout
end Gaps.Fixed
