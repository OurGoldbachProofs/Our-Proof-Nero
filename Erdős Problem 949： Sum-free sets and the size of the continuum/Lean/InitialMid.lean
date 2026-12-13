import InitialDefs
import PureMid

namespace E949.Ranked
variable {ι α : Type} [Fintype ι] [LinearOrder α] [OrderBot α]
    (ht : ι → α) (pairRank : ι → ι → α) (side : ι → Option Bool)
    {A B : Set (ι → ℚ)} {x y : ι → ℚ} {ξ η : ι}

/-- R001 §3. The spectrum before any further replications satisfies the
midpoint rule. It suffices to control the heights appearing in x, y or the
root, and the ranks of cross pairs involving the marked left coordinate. -/
theorem initial_mid
    (la : ∀ a ∈ A, ∀ i, side i = some true → a i = 0)
    (rb : ∀ b ∈ B, ∀ i, side i = some false → b i = 0)
    (agree : ∀ u : ι → ℚ, (∀ i, side i ≠ none → u i = 0) → (u ∈ A ↔ u ∈ B))
    (cross : ∀ i, side i = some false → ∀ k, side k = some true →
      ∀ j, side j = none → ht j ≤ pairRank i k)
    (am : MidRule ht pairRank A) (bm : MidRule ht pairRank B)
    (sym : ∀ v ∈ A ∪ B, -v ∈ A ∪ B)
    (lx : ∀ i, side i = some true → x i = 0)
    (ry : ∀ i, side i = some false → y i = 0)
    (hξ : side ξ = some false) (hx : x ξ ≠ 0)
    (hη : side η = some true) (hy : y η ≠ 0)
    (high : ∀ i, side i ≠ some true → ht i ≤ ht η)
    (top : ∀ i, y i ≠ 0 → ht i ≤ ht η)
    (small : rank ht pairRank (active (offsets side B y)) < ht η)
    (strong : ∀ k, side k = some true → ∀ j, ht j ≤ pairRank ξ k) :
    MidRule ht pairRank (initialSpectrum A B x y side) := by
  have pure := pure_mid ht pairRank side la rb agree cross am bm
  have closed := offsets_mid side B y ht pairRank hy hη small bm
  have vanish : ∀ z ∈ dyHull (insert x (offsets side B y)),
      ∀ i, side i = some true → z i = 0 := by
    intro z hz i hi
    exact dyHull_vanish (D := offsets side B y) (lx i hi) (fun _ hu => hu.1 i (by simp [hi])) hz
  refine initial_mid_of_positive side A B x y ht pairRank sym pure ?_
  intro z hz v hv hd
  have same : v η = y η := by
    by_contra he
    have low : height ht (y+z) ≤ ht η := by
      apply Finset.sup_le
      intro i hi
      by_cases hi' : side i = some true
      · apply top
        have n := mem_nz.mp hi
        rwa [Pi.add_apply,vanish z hz i hi',add_zero] at n
      · exact high i hi'
    have used : η ∈ nz (y+z-v) := by
      apply mem_nz.mpr
      rw [Pi.sub_apply,Pi.add_apply,vanish z hz η hη,add_zero]
      exact sub_ne_zero.mpr (Ne.symm he)
    exact (not_le_of_gt hd) (low.trans (ht_le_rank ht pairRank used))
  have in_hull : ∀ w ∈ dyHull (insert x (offsets side B y)),
      mid (y+z) (y+w) ∈ initialSpectrum A B x y side := by
    intro w hw
    exact Or.inr ⟨mid z w,dyHull_mid hz hw,Or.inl (translated_mid y)⟩
  rcases hv with (ha|hb)|⟨w,hw,he|he⟩
  · exact (hy (same.symm.trans (la v ha η hη))).elim
  · by_cases zero : z ξ = 0
    · have old := dyHull_zero (D := offsets side B y) hx (fun _ hu => hu.1 ξ (by simp [hξ])) closed hz zero
      exact Or.inl (Or.inr (bm (y+z) old.2 v hb hd))
    · have fixed : ∀ k, side k = some true → v k = y k := by
        intro k hk
        by_contra ne
        have diff : (y+z) ξ ≠ v ξ := by
          rw [Pi.add_apply,ry ξ hξ,zero_add,rb v hb ξ hξ]
          exact zero
        have diff' : (y+z) k ≠ v k := by
          rw [Pi.add_apply,vanish z hz k hk,add_zero]
          exact Ne.symm ne
        have distinct : ξ ≠ k := by
          intro e
          rw [e,hk] at hξ
          contradiction
        exact no_cross ht pairRank (y+z) v distinct diff diff' (fun j _ _ => strong k hk j) hd
      have off : v-y ∈ offsets side B y := by
        constructor
        · intro i hi
          rw [Pi.sub_apply]
          apply sub_eq_zero.mpr
          cases e : side i with
          | none => exact (hi e).elim
          | some b =>
            cases b with
            | false => rw [rb v hb i e,ry i e]
            | true => exact fixed i e
        · rwa [show y + (v-y) = v by abel]
      have mem := in_hull (v-y) (dyHull_mix.mpr ⟨0,Mix.offset off⟩)
      rwa [show y + (v-y) = v by abel] at mem
  · rw [he]
    exact in_hull w hw
  · rw [he,Pi.neg_apply,Pi.add_apply,vanish w hw η hη,add_zero] at same
    exact (hy (by linarith)).elim

#print axioms initial_mid
end E949.Ranked


