import HistoryMixedNewBasic
import HistoryMixedNewGraph

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {α σ : Type} [LinearOrder α] [OrderBot α] {X Y : Frame α}
    {l r : X.coord → Y.coord}
    {left right : (X.coord → ℚ) → (Y.coord → ℚ)}

theorem mixed_collision
    (D : Twin l r) {level : α}
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure True level)
    (hl : Relabels l left) (hr : Relabels r right)
    (bl : Branch X Y Set.univ l) (br : Branch X Y Set.univ r)
    {p : X.coord → ℚ} {j : X.coord} (ne : l j ≠ r j) (marked : p j ≠ 0)
    (spec : Y.spectrum = (left '' X.spectrum ∪ right '' X.spectrum) ∪
      {left p + right p, -(left p + right p)})
    {U : Set (Y.coord → ℚ)} {q d : Y.coord → ℚ} {k : Y.coord} {c : ℚ}
    (h : OrientedPair Y.ht Y.pair Y.spectrum U q d k c)
    (new : ∃ w ∈ tests q U d, w = left p + right p ∨ w = -(left p + right p)) :
    ∃ v a, MixedCollision X p j (D.fold k) v a (fun i => l i = r i) := by
  let t := left p + right p
  obtain ⟨root,high,b,off,_,force,_⟩ := new_geometry D T hl hr ne marked spec h new
  obtain ⟨w,hw,wp,wm⟩ := old_exists h t
  have old : w ∈ left '' X.spectrum ∪ right '' X.spectrum := by
    have mem : w ∈ Y.spectrum := by
      rcases hw with rfl|⟨u,hu,rfl⟩
      · exact h.diff
      · exact h.points _ hu
    rw [spec] at mem
    exact (show w ∈ left '' X.spectrum ∪ right '' X.spectrum ∨
      w = t ∨ w = -t from mem).resolve_right (fun s => s.elim wp wm)
  obtain ⟨v,hv,read,common,lift⟩ := old_lift_values D hl hr old
  obtain ⟨a,na,ratio⟩ := test_ratio h hw new
  change ∀ i ∉ active U, w i = a * t i at ratio
  have sep := D.separated ne
  have vals := twin_values D hl hr p j ne
  have hit : ∃ u ∈ active U, D.fold u = j := by
    cases b
    · exact ⟨l j,force _ sep.1 (by rwa [vals.1]),D.left j⟩
    · exact ⟨r j,force _ sep.2 (by rwa [vals.2]),D.right j⟩
  have opp : ∃ u ∉ active U, D.fold u = j ∧ t u = p j := by
    cases b
    · exact ⟨r j,fun m => off _ m sep.2,D.right j,vals.2⟩
    · exact ⟨l j,fun m => off _ m sep.1,D.left j,vals.1⟩
  have vk := (test_common h h.marked_outside hw).mpr h.mark
  have lk := D.onL k (Or.inl root)
  have rk := D.onR k (Or.inl root)
  have tk : t k = 2 * p (D.fold k) := by
    have y := hl.1 p (D.fold k)
    have z := hr.1 p (D.fold k)
    rw [lk] at y
    rw [rk] at z
    change left p k + right p k = _
    rw [y,z,two_mul]
  have high' : X.ht j < X.ht (D.fold k) := by
    by_contra! bad
    have hh := (bl.order _ (Set.mem_univ _) _ (Set.mem_univ _)).mp bad
    rw [lk] at hh
    exact high.not_ge hh
  have pk : p (D.fold k) ≠ 0 := by
    intro zero
    apply vk
    rw [ratio k h.marked_outside,tk,zero,mul_zero,mul_zero]
  have lowOf : ∀ i ∈ active U, low X.ht X.pair (D.fold i) j (D.fold k) := by
    obtain ⟨u,hu,fold⟩ := hit
    intro i hi
    have e := low_fold D T bl br h.small i u hi hu
    rwa [fold] at e
  refine ⟨v,a,hv,high',pk,na,?_,?_,?_,?_⟩
  · obtain ⟨u,hu,fold,tu⟩ := opp
    have nz : w u ≠ 0 := by rw [ratio u hu,tu]; exact mul_ne_zero na marked
    have e := read u nz
    rwa [fold,ratio u hu,tu] at e
  · rw [read k vk,ratio k h.marked_outside,tk]
    ring
  · intro z pz fixed vz
    have activeZ : l z ∈ active U := by
      by_contra out
      have nz : t (l z) ≠ 0 := (joined_value D hl hr p _).mpr (by rwa [D.left])
      apply mul_ne_zero na nz
      exact (ratio _ out).symm.trans ((common z fixed).symm.trans vz)
    have e := lowOf _ activeZ
    rwa [D.left] at e
  · intro z pz vz
    obtain ⟨i,fi,wi⟩ := lift z vz
    have mem : i ∈ active U := by
      by_contra out
      have nz : t i ≠ 0 := by
        intro zero
        apply wi
        rw [ratio _ out,zero,mul_zero]
      exact (joined_value D hl hr p i).mp nz (fi.symm ▸ pz)
    have e := lowOf _ mem
    rwa [fi] at e

#print axioms mixed_collision
end E949.History

