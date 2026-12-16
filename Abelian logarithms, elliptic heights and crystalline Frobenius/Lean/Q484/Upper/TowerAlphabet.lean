import Q484.Smooth.WordLocal

namespace Q484.Upper
open Q484.Smooth
open scoped Classical
noncomputable section

variable {k r : ℕ} {T : Type} (slot : T → Fin k ↪ Fin r) (m : ℕ)
local notation "Ξ" => T × ((Fin k → ℤ) ⊕ Finset (Fin k))

def towerLetter (l : Ξ) : (Fin r → ℤ) ⊕ Finset (Fin r) :=
  Sum.map (fun f => Function.extend (slot l.1) f (fun _ => 0))
    (fun s => s.map (slot l.1)) l.2

def towerShift (l : Ξ) : Fin r → ℤ :=
  if boundedLetter m l.2 then Sum.elim id (fun _ => 0) (towerLetter slot l) else 0

def towerSign (l : Ξ) : ℤ := Sum.elim (fun _ => 1) (fun s => -(-1:ℤ)^(k-s.card)) l.2

theorem towerShift_eq (l : Ξ) (hl : boundedLetter m l.2)
    (f : Fin r → ℤ) (he : towerLetter slot l = Sum.inl f) :
    towerShift slot m l = f := by
  rw [towerShift, if_pos hl, he]
  rfl

theorem towerShift_bound (l : Ξ) (i : Fin r) :
    (towerShift slot m l i).natAbs ≤ m := by
  unfold towerShift
  split
  next hl =>
    rcases l with ⟨t,f | s⟩
    · change (Function.extend (slot t) f (fun _ => (0:ℤ)) i).natAbs ≤ m
      by_cases hi : ∃ j, slot t j = i
      · obtain ⟨j,rfl⟩ := hi
        rw [(slot t).injective.extend_apply]
        exact hl j
      · rw [Function.extend_apply' _ _ _ hi]
        simp
    · exact Nat.zero_le m
  next => exact Nat.zero_le m

theorem towerSign_eq (l : Ξ) : towerSign l = 1 ∨ towerSign l = -1 := by
  rcases l with ⟨t,f | s⟩
  · exact Or.inl rfl
  · change -(-1:ℤ)^(k-s.card) = 1 ∨ -(-1:ℤ)^(k-s.card) = -1
    generalize k-s.card = n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      simp only [mul_neg, mul_one, neg_neg]
      rcases ih with h | h <;> omega

theorem towerSign_bound (l : Ξ) : (towerSign l).natAbs ≤ 1 := by
  rcases towerSign_eq l with h | h <;> simp [h]

end
end Q484.Upper
