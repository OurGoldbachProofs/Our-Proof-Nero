import GapsAppCore
import GapsAppTwo
import GapsAppStrong
open Filter Topology
namespace GapsApp
variable {D : ℕ → ℕ} {k : ℕ}

theorem growth_from_gaps (pos : ∀ n, 0 < D n)
    (h : Tendsto (fun n : ℕ => (D n : ℝ) / Real.log n) atTop (𝓝 1)) :
    Growth D := by
  let a (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, (D i : ℤ)
  have step : ∀ n, a (n+1) = a n + D n := fun _ => Finset.sum_range_succ _ _
  exact ⟨pos,a,step,growth step h⟩

theorem strengthened (k : ℕ) (hk : 0 < k) :
    (∀ D, Growth D → (∀ᶠ n in atTop, good D k n) →
      k ≤ (recurrent D k).ncard ∧ k ≤ (occurs D k).ncard) ∧
    ∃ D, Growth D ∧ (∀ l, ∀ᶠ n in atTop, good D l n) ∧
      (recurrent D k).ncard = k ∧ (occurs D k).ncard = k := by
  constructor
  · intro D g hd
    have h := strengthened_lower hk g hd
    exact ⟨h,h.trans rec_le⟩
  obtain ⟨D,pos,h,event,ub⟩ := cyclic_exists k hk
  have g := growth_from_gaps pos h
  have lb := strengthened_lower hk g (event k)
  exact ⟨D,g,event,le_antisymm (rec_le.trans ub) lb,le_antisymm ub (lb.trans rec_le)⟩

theorem density_lower (g : Growth D) (hd : ∀ k, Dense (good D k)) (k : ℕ) :
    (if k = 2 then 2 else 1) ≤ (recurrent D k).ncard := by
  split
  · rename_i eq
    subst k
    obtain ⟨_,a,step,ha⟩ := g
    obtain ⟨down,up⟩ := two_frequent D a step ha ((hd 2).imp fun n hn =>
      hn.ne (show (0:Fin 2) ≠ 1 by decide))
    let inc : Fin 2 → Fin 2 → Prop := fun i j => i < j
    let dec : Fin 2 → Fin 2 → Prop := fun i j => j < i
    have m : inc ∈ recurrent D 2 := by
      apply up.mono
      intro n h
      constructor
      · intro i j
        fin_cases i <;> fin_cases j <;> simp [h.ne,h.ne.symm]
      · funext i j
        fin_cases i <;> fin_cases j <;> simp [inc,pattern,h,not_lt.mpr h.le]
    have p : dec ∈ recurrent D 2 := by
      apply down.mono
      intro n h
      constructor
      · intro i j
        fin_cases i <;> fin_cases j <;> simp [h.ne,h.ne.symm]
      · funext i j
        fin_cases i <;> fin_cases j <;> simp [dec,pattern,h,not_lt.mpr h.le]
    have ne : inc ≠ dec := fun h => by
      have := congrFun (congrFun h 0) 1
      simp [inc,dec] at this
    have sub : ({inc,dec} : Set _) ⊆ recurrent D 2 := Set.insert_subset m (Set.singleton_subset_iff.mpr p)
    simpa [Set.ncard_pair ne] using Set.ncard_le_ncard sub
  · exact rec_pos (hd k)

#print axioms strengthened
#print axioms density_lower
end GapsApp
