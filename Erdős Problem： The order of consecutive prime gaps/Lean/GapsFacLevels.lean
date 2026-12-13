import Mathlib
open Finset
namespace Gaps.Fac
variable {K M L : ℕ}

private def shared (L i j : ℕ) :=
  (range L).filter fun t => i / 2^(L-t) = j / 2^(L-t)

def level (L : ℕ) (b : Fin (K-1)) := (shared L b.val (b.val+1)).card
def pairCost (L : ℕ) (i j : Fin K) := (shared L i.val j.val).card

private theorem same_iff {i j t : ℕ} (h : t < L) :
    i / 2^(L-t) = j / 2^(L-t) ↔ t < (shared L i j).card := by
  have mono : ∀ u v : ℕ, u ≤ v → i / 2^(L-v) = j / 2^(L-v) →
      i / 2^(L-u) = j / 2^(L-u) := by
    intro u v huv eq
    have he : L-u = (L-v) + ((L-u)-(L-v)) := by omega
    rw [he, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul j, eq]
  constructor
  · intro eq
    have hs : range (t+1) ⊆ shared L i j := by
      intro u hu
      have := mem_range.mp hu
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),mono u t (by omega) eq⟩
    simpa using card_le_card hs
  · intro lt
    by_contra ne
    have hs : shared L i j ⊆ range t := by
      intro v hv
      exact mem_range.mpr (lt_of_not_ge fun le => ne (mono _ _ le (mem_filter.mp hv).2))
    exact (not_le.mpr lt) (by simpa using card_le_card hs)

theorem level_count (hk : K=M*2^L) (ℓ : ℕ) :
    (univ.filter fun b : Fin (K-1) => level L b = ℓ).card ≤ M*2^ℓ := by
  by_cases h : ℓ < L
  · let d := 2^(L-ℓ)
    have pos : 0 < d := by unfold d; positivity
    have inc : ∀ b : Fin (K-1), level L b = ℓ → b.val/d < (b.val+1)/d := by
      intro b hb
      refine lt_of_le_of_ne (Nat.div_le_div_right (by omega)) ?_
      intro eq
      have lt : ℓ < level L b := (same_iff h).mp eq
      omega
    have eq : M*2^ℓ*d = K := by
      unfold d
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le h.le, ← hk]
    rw [← card_range (M*2^ℓ)]
    apply card_le_card_of_injOn (fun b : Fin (K-1) => b.val/d)
    · intro b _
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul pos).mpr (by omega))
    · intro a ha b hb he
      change a.val/d = b.val/d at he
      have ia := inc a (mem_filter.mp ha).2
      have ib := inc b (mem_filter.mp hb).2
      rcases lt_trichotomy a.val b.val with lt|e|gt
      · have := Nat.div_le_div_right (c:=d) (show a.val+1 ≤ b.val by omega)
        omega
      · exact Fin.ext e
      · have := Nat.div_le_div_right (c:=d) (show b.val+1 ≤ a.val by omega)
        omega
  · apply le_trans (card_filter_le _ _)
    rw [card_univ,Fintype.card_fin]
    exact le_trans (Nat.sub_le _ _) (hk ▸ Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by decide) (by omega)))

theorem dominant_eq {i j : Fin K} {b : Fin (K-1)} (lo : i.val ≤ b.val) (hi : b.val < j.val)
    (dom : ∀ c : Fin (K-1), i.val ≤ c.val → c.val < j.val → level L b ≤ level L c) :
    level L b = pairCost L i j := by
  apply le_antisymm
  · by_contra! lt
    let t := pairCost L i j
    have ht : t < L := lt_of_lt_of_le lt (by unfold level shared; simpa using
      (card_filter_le (range L) (fun r => b.val / 2^(L-r) = (b.val+1) / 2^(L-r))))
    have eq : ∀ n, i.val ≤ n → n ≤ j.val → i.val / 2^(L-t) = n / 2^(L-t) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => intro; rfl
      | succ n h ih =>
        intro le
        apply (ih (by omega)).trans
        exact (same_iff ht).mpr (lt_of_lt_of_le lt (dom ⟨n,by omega⟩ h le))
    exact (lt_irrefl t) ((same_iff ht).mp (eq j.val (by omega) le_rfl))
  · apply card_le_card
    intro t ht
    obtain ⟨mem,eq⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem, le_antisymm (Nat.div_le_div_right (by omega))
      ((Nat.div_le_div_right (show b.val+1 ≤ j.val by omega)).trans
      (eq.ge.trans (Nat.div_le_div_right lo)))⟩
private theorem pair_level (K d : ℕ) (hd : 0 < d) :
    2 * (∑ i : Fin K, ∑ j : Fin K, if i < j ∧ i.val/d = j.val/d then 1 else 0) ≤ K*d := by
  let f (i j : Fin K) : ℕ := if i < j ∧ i.val/d = j.val/d then 1 else 0
  change 2 * (∑ i, ∑ j, f i j) ≤ _
  have he : (∑ i, ∑ j, f i j) = ∑ i, ∑ j, f j i := sum_comm
  rw [two_mul]
  calc
    _ = ∑ i, ∑ j, (f i j + f j i) := by simp only [sum_add_distrib,← he]
    _ ≤ ∑ _ : Fin K, d := by
      apply sum_le_sum
      intro i _
      calc
        _ ≤ ∑ j : Fin K, if i.val/d = j.val/d then 1 else 0 := by
          apply sum_le_sum
          intro j _
          unfold f
          split_ifs <;> omega
        _ ≤ d := by
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
          conv_rhs => rw [← card_range d]
          apply card_le_card_of_injOn (fun j : Fin K => j.val % d)
          · exact fun j _ => mem_range.mpr (Nat.mod_lt _ hd)
          · intro j hj k hk h
            have ej := Nat.mod_add_div j.val d
            have ek := Nat.mod_add_div k.val d
            rw [← (mem_filter.mp hj).2] at ej
            rw [← (mem_filter.mp hk).2] at ek
            change j.val%d = k.val%d at h
            exact Fin.ext (by omega)
    _ = K*d := by simp

private theorem dyads (L : ℕ) : (∑ t ∈ range L, 2^(L-t)) ≤ 2 * 2^L := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero,pow_succ]
    omega

theorem pairCost_le_sum (hk : K=M*2^L) :
    (∑ i : Fin K, ∑ j : Fin K, if i<j then pairCost L i j else 0)*M ≤ K^2 := by
  have he (i j : Fin K) : (if i<j then pairCost L i j else 0) =
      ∑ t ∈ range L, if i<j ∧ i.val/2^(L-t) = j.val/2^(L-t) then 1 else 0 := by
    by_cases h : i<j
    · simp [h,pairCost,shared,← sum_filter]
    · simp [h]
  simp_rw [he]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
  rw [← mul_assoc]
  simp_rw [show ∀ i : Fin K, (∑ j : Fin K, ∑ t ∈ range L, if i<j ∧ i.val/2^(L-t) = j.val/2^(L-t) then 1 else 0) =
    ∑ t ∈ range L, ∑ j : Fin K, if i<j ∧ i.val/2^(L-t) = j.val/2^(L-t) then 1 else 0 from fun _ => sum_comm]
  rw [sum_comm, mul_sum]
  apply le_trans (Nat.mul_le_mul_right M (sum_le_sum fun t _ => pair_level K (2^(L-t)) (by positivity)))
  rw [← mul_sum]
  apply le_trans (Nat.mul_le_mul_right M (Nat.mul_le_mul_left K (dyads L)))
  rw [hk]
  ring_nf <;> exact le_rfl

#print axioms pairCost_le_sum
#print axioms dominant_eq
#print axioms level_count
end Gaps.Fac
