import GapsAppBounds
import GapsAppBlocks
open Filter Topology
namespace GapsApp
theorem increasing {D : ℕ → ℕ} {k n : ℕ}
    (dup : ∀ x, D x > D (x+1) → D (x+1) = D (x+2) ∧ (0 < x → D (x-1) = D x))
    (hk : 3 ≤ k) (hd : good D k n) :
    StrictMono (fun i : Fin k => D (n+i.val)) := by
  have adj : ∀ i : ℕ, i + 1 < k → D (n+i) < D (n+i+1) := by
    intro i hi
    have hne : D (n+i) ≠ D (n+i+1) := by
      rw [Nat.add_assoc]
      exact hd.ne (show (⟨i,by omega⟩ : Fin k) ≠ ⟨i+1,hi⟩ by intro he; have he' := congrArg Fin.val he; simp only [Fin.val_mk] at he'; omega)
    refine hne.lt_or_gt.resolve_right ?_
    intro h
    obtain ⟨r,l⟩ := dup _ h
    by_cases z : i = 0
    · subst i
      simp only [Nat.add_zero] at r
      exact hd.ne (show (⟨1,by omega⟩ : Fin k) ≠ ⟨2,by omega⟩ by intro he; have he' := congrArg Fin.val he; simp only [Fin.val_mk] at he'; omega) r
    · have e := l (by omega)
      rw [show n+i-1 = n+(i-1) by omega] at e
      exact hd.ne (show (⟨i-1,by omega⟩ : Fin k) ≠ ⟨i,by omega⟩ by intro he; have he' := congrArg Fin.val he; simp only [Fin.val_mk] at he'; omega) e
  intro i j hij
  change D (n+i.val) < D (n+j.val)
  have step : ∀ x : ℕ, i.val < x → x < k → D (n+i.val) < D (n+x) := by
    intro x
    induction x with
    | zero => omega
    | succ x ih =>
      intro hx hu
      rw [← Nat.add_assoc]
      by_cases h : i.val = x
      · rw [h]; exact adj _ hu
      · exact (ih (by omega) (by omega)).trans (adj _ hu)
  exact step _ hij j.isLt

theorem upper_large {D : ℕ → ℕ} {k : ℕ}
    (dup : ∀ x, D x > D (x+1) → D (x+1) = D (x+2) ∧ (0 < x → D (x-1) = D x))
    (hk : 3 ≤ k) : (occurs D k).ncard ≤ 1 := by
  have sub : occurs D k ⊆ {(fun i j : Fin k => i < j)} := by
    rintro p ⟨n,hn,rfl⟩
    apply Set.mem_singleton_iff.mpr
    funext i j
    exact propext (increasing dup hk hn).lt_iff_lt
  simpa using Set.ncard_le_ncard sub

theorem comparison :
    (∀ D, Growth D → (∀ k, Dense (good D k)) → ∀ k,
      (if k = 2 then 2 else 1) ≤ (recurrent D k).ncard ∧
      (if k = 2 then 2 else 1) ≤ (occurs D k).ncard) ∧
    ∃ D, Growth D ∧ (∀ k, Dense (good D k)) ∧ ∀ k,
      (recurrent D k).ncard = (if k = 2 then 2 else 1) ∧
      (occurs D k).ncard = (if k = 2 then 2 else 1) := by
  constructor
  · intro D g hd k
    have h := density_lower g hd k
    exact ⟨h,h.trans rec_le⟩
  obtain ⟨D,pos,h,dup,freq⟩ := blocks_exist
  have g := growth_from_gaps pos h
  have hd : ∀ k, Dense (good D k) := fun k => (freq k).imp fun _ h => h.injective
  refine ⟨D,g,hd,?_⟩
  intro k
  have lb := density_lower g hd k
  have ub : (occurs D k).ncard ≤ if k = 2 then 2 else 1 := by
    by_cases h : k ≤ 2
    · exact small_card k h
    · rw [if_neg (by omega)]
      exact upper_large dup (by omega)
  exact ⟨le_antisymm (rec_le.trans ub) lb,le_antisymm ub (lb.trans rec_le)⟩

#print axioms comparison
#print axioms strengthened
end GapsApp
