import GapsDenTransfer
import GapsBase
open Finset Filter
open scoped Classical
namespace Gaps.Density
def Good (R : ℝ) (π : Equiv.Perm (Fin 3)) (a b : ℝ) (p : ℕ) :=
  ∃ d : Fin 3 → ℕ, Realizes p d ∧ HasOrder d π ∧ Separated R d ∧
    (∀ i, a < d i) ∧ ∑ i, (d i : ℝ) < b

def Clear (H : Finset ℕ) (y n : ℕ) := ∀ t : ℕ, t ≤ y → Nat.Prime (n+t) → t ∈ H

theorem successful {N y : ℕ} {S : Finset (Finset ℕ)} {w : Finset ℕ → ℕ → ℝ}
    (hn : ∀ H ∈ S, ∀ n ∈ Ioc N (2*N), 0 ≤ w H n)
    (P : ℕ → Prop) {a b u : ℝ} (hu : 0 < u)
    (events : ∀ H ∈ S, ∃ E : ℕ → Prop,
      (a ≤ ∑ n ∈ Ioc N (2*N), if E n then w H n else 0) ∧
      ∀ n, E n → Clear H y n → P n)
    (extra : ∑ H ∈ S, ∑ n ∈ Ioc N (2*N), ∑ t ∈ range (y+1) \ H,
        (if Nat.Prime (n+t) then w H n else 0) ≤ b)
    (sq : ∑ n ∈ Ioc N (2*N), (∑ H ∈ S, w H n)^2 ≤ u*N)
    {δ : ℝ} (hd : 0 ≤ δ) (mass : δ*N ≤ S.card * a - b) (hN : 0 < N) :
    δ^2 / u * N ≤ (((Ioc N (2*N)).filter P).card : ℝ) := by
  choose! E hE he using events
  let cost := fun (H : Finset ℕ) (n : ℕ) => ∑ t ∈ range (y+1) \ H,
    if Nat.Prime (n+t) then w H n else 0
  have nn : ∀ H ∈ S, ∀ n ∈ Ioc N (2*N), ∀ t : ℕ,
      0 ≤ if Nat.Prime (n+t) then w H n else 0 := by
    intro H h n m t
    split <;> [exact hn H h n m; exact le_rfl]
  have pos : ∀ H ∈ S, ∀ n ∈ Ioc N (2*N), 0 ≤ cost H n :=
    fun H h n m => sum_nonneg fun t _ => nn H h n m t
  have bad : ∀ H ∈ S, ∀ n ∈ Ioc N (2*N), ¬ Clear H y n → w H n ≤ cost H n := by
    intro H h n m no
    unfold Clear at no
    push Not at no
    obtain ⟨t,lt,prime,out⟩ := no
    have ht : t ∈ range (y+1) \ H := mem_sdiff.mpr ⟨mem_range.mpr (by omega),out⟩
    simpa only [if_pos prime] using single_le_sum (f := fun t => if Nat.Prime (n+t) then w H n else 0)
      (fun t _ => nn H h n m t) ht
  have low : (S.card : ℝ)*a ≤ ∑ H ∈ S, ∑ n ∈ Ioc N (2*N), if E H n then w H n else 0 := by
    simpa using sum_le_sum hE
  have le : 0 ≤ δ*(N:ℝ) := by positivity
  have hb := transfer S (Ioc N (2*N)) w E (fun H n => Clear H y n) cost hn pos bad
    low extra sq (sub_nonneg.mp (le.trans mass))
  have sub : ((Ioc N (2*N)).filter fun n => ∃ H ∈ S, E H n ∧ Clear H y n) ⊆
      ((Ioc N (2*N)).filter P) := by
    intro n h
    obtain ⟨m,H,hs,e,c⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨m,he H hs n e c⟩
  have bound := (pow_le_pow_left₀ le mass 2).trans
    (hb.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) (by positivity)))
  apply le_of_mul_le_mul_right _ (show 0 < u*(N:ℝ) by positivity)
  convert bound using 1
  field_simp
  <;> ring
#print axioms successful
end Gaps.Density
