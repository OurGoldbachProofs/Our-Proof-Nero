import GapsAppBase
open Filter Topology
namespace GapsApp
open scoped Classical
variable {D : ℕ → ℕ} {k : ℕ}

theorem Dense.imp {P Q : ℕ → Prop} (h : Dense P) (f : ∀ n, P n → Q n) : Dense Q := by
  intro ε he
  filter_upwards [h ε he] with n hn
  apply le_trans hn
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ fun i _ => f i)

theorem Dense.freq {P : ℕ → Prop} (h : Dense P) : ∃ᶠ n in atTop, P n := by
  intro bad
  obtain ⟨a,ha⟩ := eventually_atTop.1 bad
  obtain ⟨n,hn,hc⟩ := ((h (1/2) (by norm_num)).and (eventually_gt_atTop (2*a))).exists
  have sub : (Finset.range n).filter P ⊆ Finset.range a := by
    intro x hx
    exact Finset.mem_range.mpr (lt_of_not_ge fun h => ha x h (Finset.mem_filter.mp hx).2)
  have b := Finset.card_le_card sub
  rw [Finset.card_range] at b
  have b' : (((Finset.range n).filter P).card : ℝ) ≤ a := by exact_mod_cast b
  have hc' : (2:ℝ)*a < n := by exact_mod_cast hc
  linarith

theorem rec_sub : recurrent D k ⊆ occurs D k :=
  fun _ hp => Filter.Frequently.exists hp

theorem rec_le : (recurrent D k).ncard ≤ (occurs D k).ncard :=
  Set.ncard_le_ncard rec_sub

theorem rec_pos (h : Dense (good D k)) : 1 ≤ (recurrent D k).ncard := by
  have ex : (recurrent D k).Nonempty := by
    by_contra hn
    have ev : ∀ p : Fin k → Fin k → Prop,
        ∀ᶠ n in atTop, ¬ (good D k n ∧ pattern D k n = p) := by
      intro p
      exact not_frequently.mp (fun hp => hn ⟨p,hp⟩)
    obtain ⟨n,hg,hm⟩ := (h.freq.and_eventually (eventually_all.mpr ev)).exists
    exact hm _ ⟨hg,rfl⟩
  obtain ⟨x,hx⟩ := ex
  simpa using Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hx)

theorem small_card (k : ℕ) (h : k ≤ 2) :
    (occurs D k).ncard ≤ if k = 2 then 2 else 1 := by
  have cmp : ∀ n, good D k n → ∃ b : Bool, pattern D k n =
      fun i j => if b then i < j else j < i := by
    intro n hn
    by_cases e : k = 2
    · subst k
      have ne : D (n+0) ≠ D (n+1) := hn.ne (show (0:Fin 2) ≠ 1 by decide)
      rcases ne.lt_or_gt with lt|gt
      · refine ⟨true,?_⟩
        funext i j
        fin_cases i <;> fin_cases j <;> simp [pattern,show D n < D (n+1) by simpa using lt,
          not_lt_of_ge (le_of_lt (show D n < D (n+1) by simpa using lt))]
      · refine ⟨false,?_⟩
        funext i j
        fin_cases i <;> fin_cases j <;> simp [pattern,show D (n+1) < D n by simpa using gt,
          not_lt_of_ge (le_of_lt (show D (n+1) < D n by simpa using gt))]
    · refine ⟨true,?_⟩
      funext i j
      have : i = j := by omega
      simp [this,pattern]
  split
  · have sub : occurs D k ⊆ {(fun i j : Fin k => i < j), (fun i j : Fin k => j < i)} := by
      rintro p ⟨n,hn,rfl⟩
      obtain ⟨b,hb⟩ := cmp n hn
      cases b <;> simp [hb]
    apply (Set.ncard_le_ncard sub).trans
    exact Set.ncard_insert_le _ _ |>.trans (by simp)
  · rename_i ne
    have sub : occurs D k ⊆ {(fun _ _ : Fin k => False)} := by
      rintro p ⟨n,_,rfl⟩
      apply Set.mem_singleton_iff.mpr
      funext i j
      have : i = j := by omega
      simp [this,pattern]
    simpa using Set.ncard_le_ncard sub
#print axioms small_card
end GapsApp
