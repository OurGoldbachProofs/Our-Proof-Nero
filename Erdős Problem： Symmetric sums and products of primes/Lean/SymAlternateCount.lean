import SymDensity

namespace SymPrime
noncomputable section
open scoped Classical

def changes (k : ℕ) : Finset ℕ :=
  (Finset.range k).filter fun i =>
    0 < i ∧ i+1 < k ∧ productDifference k i * productDifference k (i+1) < 0

theorem product_ne_zero {i k : ℕ} (hi : 0 < i) (hik : i < k) :
    productDifference k i ≠ 0 := by
  intro h
  have eq : p k ^ 2 = p (k-i) * p (k+i) := by
    unfold productDifference at h
    exact_mod_cast sub_eq_zero.mp h
  have hp (n : ℕ) : (p n).Prime := Nat.prime_nth_prime _
  have dvd : p (k+i) ∣ p k ^ 2 := by rw [eq]; exact dvd_mul_left _ _
  have le := Nat.le_of_dvd (hp k).pos ((hp (k+i)).dvd_of_dvd_pow dvd)
  have lt : p k < p (k+i) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    (show k-1 < k+i-1 by omega)
  exact lt.not_ge le

theorem between_flip {f : ℕ → ℝ} {a b : ℕ} {s : ℝ}
    (hab : a < b) (ha : 0 < s * f a) (hb : 0 < -s * f b)
    (nz : ∀ i, a ≤ i → i ≤ b → f i ≠ 0) :
    ∃ i : ℕ, a ≤ i ∧ i < b ∧ f i * f (i+1) < 0 := by
  by_contra! hn
  have pos (i : ℕ) (h : a ≤ i) (h' : i ≤ b) : 0 < s * f i := by
    induction i, h using Nat.le_induction with
    | base => exact ha
    | succ i h ih =>
      have prev := ih (by omega)
      have prod := hn i h (by omega)
      have ne := nz i h (by omega)
      have ne' := nz (i+1) (by omega) h'
      have hp : 0 < f i * f (i+1) := lt_of_le_of_ne prod (mul_ne_zero ne ne').symm
      have H := mul_pos prev hp
      apply pos_of_mul_pos_right _ (sq_nonneg (f i))
      convert H using 1; ring
  rw [neg_mul] at hb
  linarith [pos b hab.le le_rfl]

theorem changes_lower_bound {R : Set ℕ} {L : ℕ → ℕ} {k t : ℕ} {σ : ℝ}
    {r : Fin (t+1) → ℕ} (hr : StrictMono r)
    (h : ∀ n, radius R L k (((-1:ℝ)^n.val)*σ) (r n)) :
    t ≤ (changes k).card := by
  have step (n : Fin t) : ∃ i, r n.castSucc ≤ i ∧ i < r n.succ ∧ i ∈ changes k := by
    have hleft := h n.castSucc
    have hright := h n.succ
    have hs : 0 < -(((-1:ℝ)^n.val)*σ) * productDifference k (r n.succ) := by
      simpa only [Fin.val_succ,pow_succ,mul_neg_one,neg_mul] using hright.2.2.2.2.2.2
    obtain ⟨i,hi,hi',hflip⟩ := between_flip (f := productDifference k)
      (hr (Fin.castSucc_lt_succ (i := n))) hleft.2.2.2.2.2.2 hs (fun j hj hj' =>
      product_ne_zero (lt_of_lt_of_le hleft.2.1 hj) (lt_of_le_of_lt hj' hright.2.2.1))
    have hk := hright.2.2.1
    refine ⟨i,hi,hi',Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hi'.trans hk),?_,?_,hflip⟩⟩
    · exact lt_of_lt_of_le hleft.2.1 hi
    · exact lt_of_le_of_lt (Nat.succ_le_of_lt hi') hk
  choose j hj using step
  have inc : StrictMono j := by
    intro i l hil
    exact lt_of_lt_of_le (hj i).2.1 ((hr.monotone (Fin.succ_le_castSucc_iff.mpr hil)).trans (hj l).1)
  have card := Fintype.card_le_of_injective (fun i : Fin t => (⟨j i,(hj i).2.2⟩ : ↥(changes k)))
    (fun _ _ eq => inc.injective (congrArg Subtype.val eq))
  simpa using card

theorem changes_density {R : Set ℕ} {L : ℕ → ℕ} {σ : ℝ} {t : ℕ}
    (h : density {k | ∃ r : Fin (t+1) → ℕ, StrictMono r ∧ ∀ n,
      radius R L k (((-1:ℝ)^n.val)*σ) (r n)} 1) :
    density {k | (changes k).card < t} 0 := by
  apply density_mono_zero (density_complement_zero h)
  intro k hk ha
  obtain ⟨r,hr,hc⟩ := ha
  exact (changes_lower_bound hr hc).not_gt hk

#print axioms changes_lower_bound
#print axioms changes_density
end
end SymPrime
