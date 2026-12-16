import Q484.Crystal.DefectRank
import Q484.Crystal.DefectCardinal
import Q484.Crystal.DefectTower

namespace Q484.Crystal

variable (F : Type) {K α : Type} [Field F] [Field K] [Algebra F K] [DecidableEq α]
    (p : α → Set K) (h : periodBounds F p)

theorem period_trdeg_submodular (s t : Finset α) :
    Algebra.trdeg F (periodField F p (s ∪ t)) + Algebra.trdeg F (periodField F p (s ∩ t)) ≤
      Algebra.trdeg F (periodField F p s) + Algebra.trdeg F (periodField F p t) := by
  rw [periodField_union]
  exact (add_le_add le_rfl (trdeg_monotone F (periodField_inter_le F p s t))).trans
    (defect_tower F (periodField F p s) (periodField F p t))

include h

theorem periodRank_submodular (s t : Finset α) :
    periodRank F p (s ∪ t) + periodRank F p (s ∩ t) ≤ periodRank F p s + periodRank F p t := by
  have hs := period_trdeg_submodular F p s t
  simp only [← periodRank_cast F p h] at hs
  exact_mod_cast hs

theorem period_defect_laws :
    (∀ s, periodDefect (periodRank F p) s = 0 ∨ periodDefect (periodRank F p) s = 1) ∧
    Monotone (periodDefect (periodRank F p)) ∧
    ∀ s t, periodDefect (periodRank F p) s + periodDefect (periodRank F p) t ≤
      periodDefect (periodRank F p) (s ∪ t) + periodDefect (periodRank F p) (s ∩ t) :=
  ⟨defect_binary _ (periodRank_bounds F p h),
   defect_monotone _ (periodRank_bounds F p h) (periodRank_submodular F p h),
   defect_supermodular _ (periodRank_bounds F p h) (periodRank_submodular F p h)⟩

theorem period_defect_classification :
    (∀ t, Algebra.trdeg F (periodField F p t) = ((3 * t.card : ℕ) : Cardinal)) ∨
    ∃! s, periodDefect (periodRank F p) s = 1 ∧
      ∀ t, periodDefect (periodRank F p) t = 1 ↔ s ⊆ t := by
  by_cases hex : ∃ s, periodDefect (periodRank F p) s = 1
  · exact .inr (defect_principal _ (periodRank_bounds F p h) (periodRank_submodular F p h) hex)
  left
  intro t
  have hd := ((period_defect_laws F p h).1 t).resolve_right (fun ht => hex ⟨t,ht⟩)
  have hb := periodRank_bounds F p h t
  unfold periodDefect at hd
  rw [← periodRank_cast F p h t, show periodRank F p t = 3 * t.card by omega]

variable {G : Type*} [Group G] [MulAction G α]
    (inv : ∀ (g : G) (t : Finset α),
      Algebra.trdeg F (periodField F p (t.image (fun x => g • x))) =
      Algebra.trdeg F (periodField F p t))

include inv

omit h in
theorem period_least_stable (s : Finset α)
    (hs : ∀ t, periodDefect (periodRank F p) t = 1 ↔ s ⊆ t) (g : G) :
    s.image (fun x => g • x) = s := by
  apply defect_stable s (fun t => periodDefect (periodRank F p) t = 1) hs _ g
  intro a t
  have hi : ∀ (b : G) (u : Finset α), periodRank F p (u.image (fun x => b • x)) = periodRank F p u :=
    fun b u => congrArg Cardinal.toNat (inv b u)
  rw [defect_invariant _ hi a t]

theorem period_full_of_no_orbit (t : Finset α) (ht : ¬ ∃ x : α, ∀ g : G, g • x ∈ t) :
    Algebra.trdeg F (periodField F p t) = ((3 * t.card : ℕ) : Cardinal) := by
  have hi : ∀ (b : G) (u : Finset α), periodRank F p (u.image (fun x => b • x)) = periodRank F p u :=
    fun b u => congrArg Cardinal.toNat (inv b u)
  rw [← periodRank_cast F p h t,
    defect_no_orbit _ (periodRank_bounds F p h) (periodRank_submodular F p h) hi t ht]

end Q484.Crystal
