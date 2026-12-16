import Mathlib

namespace Q484.Curve

theorem sigmaMaximum {σ : Type*} [Fintype σ] {g d m n : ℕ} (a : σ → ℕ)
    (hg : g = ∑ s, n * a s) (hd : d = Fintype.card σ * n ^ 2)
    (pos : 0 < d) (small : ∃ s, m*n < a s)
    (unequal : ¬∀ s t, a s = a t) :
    ∃ t, (∀ s, a s ≤ a t) ∧ m*n < a t ∧ g*n < a t*d := by
  classical
  obtain ⟨i,hi⟩ := small
  obtain ⟨t,_,ht⟩ := Finset.exists_max_image Finset.univ a ⟨i,Finset.mem_univ i⟩
  have hm (s) := ht s (Finset.mem_univ s)
  have strict : ∃ s, a s < a t := by
    by_contra! he
    exact unequal (fun s r => (le_antisymm (hm s) (he s)).trans
      (le_antisymm (hm r) (he r)).symm)
  obtain ⟨s,hs⟩ := strict
  have hn : 0 < n := Nat.pos_of_ne_zero (by
    intro h
    simp [hd,h] at pos)
  refine ⟨t,hm,hi.trans_le (hm i),?_⟩
  rw [hg,hd,Finset.sum_mul]
  calc
    _ < ∑ _ : σ, n * a t * n :=
      Finset.sum_lt_sum (fun j _ => Nat.mul_le_mul_right n (Nat.mul_le_mul_left n (hm j)))
        ⟨s,Finset.mem_univ _,Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hs hn) hn⟩
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]; ring

end Q484.Curve
