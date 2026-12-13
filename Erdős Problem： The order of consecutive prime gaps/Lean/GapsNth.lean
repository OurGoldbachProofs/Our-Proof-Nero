import GapsBase

namespace Gaps
variable {k n : ℕ} {d : Fin k → ℕ}

theorem realizes_nth_iff : Realizes (Nat.nth Nat.Prime n) d ↔
    d = fun i : Fin k => Nat.nth Nat.Prime (n+i.val+1) - Nat.nth Nat.Prime (n+i.val) := by
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  constructor
  · rintro ⟨P,start,inc,prime,gaps,adj⟩
    have h (i : Fin (k+1)) : P i = Nat.nth Nat.Prime (n+i.val) := by
      induction i using Fin.induction with
      | zero => exact start
      | succ i ih =>
        have hlt := inc (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
        rw [ih] at hlt
        change P i.succ = Nat.nth Nat.Prime (n+i.val+1)
        apply le_antisymm
        · by_contra! lt
          exact adj i _ (by rw [ih]; exact mono (Nat.lt_succ_self _)) lt (Nat.prime_nth_prime _)
        · by_contra! lt
          exact hlt.not_ge (Nat.le_nth_of_lt_nth_succ lt (prime i.succ))
    funext i
    rw [← gaps i, h, h]
    rfl
  · rintro rfl
    refine ⟨fun i => Nat.nth Nat.Prime (n+i.val), rfl, ?_, fun _ => Nat.prime_nth_prime _,
      fun _ => rfl, ?_⟩
    · exact fun _ _ h => mono (Nat.add_lt_add_left h _)
    · intro i t lt gt hp
      exact lt.not_ge (Nat.le_nth_of_lt_nth_succ (k := n+i.val) gt hp)

private theorem realizes_prime {p : ℕ} (h : Realizes p d) : p.Prime := by
  obtain ⟨P,rfl,_,prime,_⟩ := h
  exact prime 0

theorem recurs_nth_iff : Recurs d ↔ ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧
    d = fun i : Fin k => Nat.nth Nat.Prime (n+i.val+1) - Nat.nth Nat.Prime (n+i.val) := by
  constructor
  · intro h B
    obtain ⟨p,le,hp⟩ := h (Nat.nth Nat.Prime B)
    have eq := Nat.nth_count (realizes_prime hp)
    refine ⟨Nat.count Nat.Prime p, (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mp ?_,
      realizes_nth_iff.mp ?_⟩
    · rwa [eq]
    · rwa [eq]
  · intro h B
    obtain ⟨m,le,hm⟩ := h B
    exact ⟨_,le.trans (by have := Nat.add_two_le_nth_prime m; omega :
      m ≤ Nat.nth Nat.Prime m), realizes_nth_iff.mpr hm⟩

theorem recurs_infinite_nth_iff : Recurs d ↔
    {n : ℕ | d = fun i : Fin k =>
      Nat.nth Nat.Prime (n+i.val+1) - Nat.nth Nat.Prime (n+i.val)}.Infinite := by
  rw [recurs_nth_iff, Set.infinite_iff_exists_gt]
  constructor
  · intro h B
    obtain ⟨m,le,hm⟩ := h (B+1)
    exact ⟨m, hm, le⟩
  · intro h B
    obtain ⟨m,hm,lt⟩ := h B
    exact ⟨m,lt.le,hm⟩

theorem recurring_infinite_nth_iff {π : Equiv.Perm (Fin k)} : Recurring π ↔
    {n : ℕ | HasOrder (fun i : Fin k =>
      Nat.nth Nat.Prime (n+i.val+1) - Nat.nth Nat.Prime (n+i.val)) π}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  constructor
  · intro h B
    obtain ⟨p,le,d,ord,hp⟩ := h (Nat.nth Nat.Prime (B+1))
    have eq := Nat.nth_count (realizes_prime hp)
    have e := (realizes_nth_iff (n := Nat.count Nat.Prime p) (d := d)).mp (by rwa [eq])
    refine ⟨Nat.count Nat.Prime p, by rw [e] at ord; exact ord, ?_⟩
    exact (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mp (le.trans_eq eq.symm)
  · intro h B
    obtain ⟨m,hm,lt⟩ := h B
    exact ⟨Nat.nth Nat.Prime m, by have := Nat.add_two_le_nth_prime m; omega,
      _,hm,realizes_nth_iff.mpr rfl⟩

#print axioms realizes_nth_iff
#print axioms recurs_nth_iff
#print axioms recurs_infinite_nth_iff
#print axioms recurring_infinite_nth_iff
end Gaps
