import InitialFree
import InitialMid
import InitialRestrict
import RankNormalize

namespace E949.Ranked
open scoped Classical
noncomputable section
variable {ι α : Type} [Fintype ι] [LinearOrder α] [OrderBot α]
    (ht : ι → α) (pairRank : ι → ι → α) (side : ι → Option Bool)
    {A B : Set (ι → ℚ)} {x y : ι → ℚ} {ξ : ι}

def rootCoords (side : ι → Option Bool) : Finset ι :=
  Finset.univ.filter (fun i => side i = none)

theorem highest_right (hξ : side ξ = some false)
    (higher : ∀ i, side i ≠ some true → ht i < height ht y) :
    ∃ η, side η = some true ∧ y η ≠ 0 ∧ height ht y = ht η := by
  have atξ := higher ξ (by simp [hξ])
  have nonempty : (nz y).Nonempty := by
    by_contra h
    apply atξ.not_ge
    exact Finset.sup_le fun i hi => (h ⟨i,hi⟩).elim
  obtain ⟨η,hη,maximal⟩ := Finset.exists_max_image (nz y) ht nonempty
  have eq : height ht y = ht η :=
    le_antisymm (Finset.sup_le maximal) (Finset.le_sup (f := ht) hη)
  exact ⟨η,by by_contra h; exact (higher η h).ne eq.symm,mem_nz.mp hη,eq⟩

theorem offsets_subset : active (offsets side B y) ⊆ rootCoords side := by
  intro i hi
  obtain ⟨u,hu,ne⟩ := mem_active.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by by_contra h; exact ne (hu.1 i h)⟩

/-- All initial obligations of Lemma 3 before iterating the copy operation. -/
theorem initial_good
    (la : ∀ a ∈ A, ∀ i, side i = some true → a i = 0)
    (rb : ∀ b ∈ B, ∀ i, side i = some false → b i = 0)
    (agree : ∀ u : ι → ℚ, (∀ i, side i ≠ none → u i = 0) → (u ∈ A ↔ u ∈ B))
    (cross : ∀ i, side i = some false → ∀ k, side k = some true →
      ∀ j, side j = none → ht j ≤ rank ht pairRank {i,k})
    (am : MidRule ht pairRank A) (bm : MidRule ht pairRank B)
    (fa : Free A) (fb : Free B)
    (sa : ∀ v ∈ A, -v ∈ A) (sb : ∀ v ∈ B, -v ∈ B)
    (lx : ∀ i, side i = some true → x i = 0)
    (ry : ∀ i, side i = some false → y i = 0)
    (hξ : side ξ = some false) (hx : x ξ ≠ 0)
    (above : rank ht pairRank (rootCoords side) < ht ξ)
    (higher : ∀ i, side i ≠ some true → ht i < height ht y)
    (strong : ∀ k, side k = some true → ∀ j, ht j ≤ rank ht pairRank {ξ,k})
    (avoid : ∀ u ∈ dyHull (insert x (offsets side B y)),
      ∀ v ∈ dyHull (insert x (offsets side B y)), u-v ∉ A) :
    x+y ∈ initialSpectrum A B x y side ∧
    (∀ z ∈ initialSpectrum A B x y side, -z ∈ initialSpectrum A B x y side) ∧
    Free (initialSpectrum A B x y side) ∧
    MidRule ht pairRank (initialSpectrum A B x y side) ∧
    (∀ u : ι → ℚ, (∀ i, side i = some true → u i = 0) → (u ∈ initialSpectrum A B x y side ↔ u ∈ A)) ∧
    (∀ u : ι → ℚ, (∀ i, side i = some false → u i = 0) → (u ∈ initialSpectrum A B x y side ↔ u ∈ B)) := by
  obtain ⟨η,hη,hy,he⟩ := highest_right ht side hξ higher
  have small : rank ht pairRank (active (offsets side B y)) < ht η :=
    lt_of_le_of_lt (rank_mono ht pairRank (offsets_subset side))
      (above.trans ((higher ξ (by simp [hξ])).trans_eq he))
  have closed := offsets_mid side B y ht pairRank hy hη small bm
  have sym : ∀ v ∈ A ∪ B, -v ∈ A ∪ B := by
    rintro v (h|h)
    · exact Or.inl (sa v h)
    · exact Or.inr (sb v h)
  refine ⟨initial_sum side A B x y,initial_neg side A B x y sym,
    initial_free side la rb agree fa fb sym lx ry hξ hx hη hy closed avoid,?_,
    fun _ => initial_left side rb agree lx hη hy,
    fun _ => initial_right side la agree sb ry hξ hx closed⟩
  apply (midRule_pairClosure ht pairRank _).mp
  refine initial_mid ht (pairClosure ht pairRank) side la rb agree cross
    ((midRule_pairClosure ht pairRank _).mpr am)
    ((midRule_pairClosure ht pairRank _).mpr bm) sym lx ry hξ hx hη hy ?_ ?_ ?_ strong
  · exact fun i hi => ((higher i hi).trans_eq he).le
  · intro i hi
    rw [← he]
    exact Finset.le_sup (f := ht) (mem_nz.mpr hi)
  · rwa [rank_pairClosure]

#print axioms initial_good
end
end E949.Ranked

