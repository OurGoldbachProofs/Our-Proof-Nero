import HullMid
import RankTrigger

namespace E949.Ranked

variable {ι : Type}
    (side : ι → Option Bool) (A B : Set (ι → ℚ)) (x y : ι → ℚ)

def offsets (side : ι → Option Bool) (B : Set (ι → ℚ)) (y : ι → ℚ) : Set (ι → ℚ) :=
  {u | (∀ i, side i ≠ none → u i = 0) ∧ y+u ∈ B}

def initialSpectrum (A B : Set (ι → ℚ)) (x y : ι → ℚ) (side : ι → Option Bool) :
    Set (ι → ℚ) :=
  (A ∪ B) ∪ {z | ∃ w ∈ dyHull (insert x (offsets side B y)), z = y+w ∨ z = -(y+w)}

theorem initial_sum : x+y ∈ initialSpectrum A B x y side :=
  Or.inr ⟨x,dyHull_mix.mpr ⟨1,Mix.point⟩,Or.inl (add_comm x y)⟩

theorem initial_neg (sym : ∀ v ∈ A ∪ B, -v ∈ A ∪ B) :
    ∀ v ∈ initialSpectrum A B x y side, -v ∈ initialSpectrum A B x y side := by
  rintro v (h|⟨w,hw,rfl|rfl⟩)
  · exact Or.inl (sym v h)
  · exact Or.inr ⟨w,hw,Or.inr rfl⟩
  · exact Or.inr ⟨w,hw,Or.inl (neg_neg _)⟩

theorem translated_mid {u v : ι → ℚ} :
    mid (y+u) (y+v) = y + mid u v := by
  funext i
  simp only [mid,Pi.add_apply]
  ring

variable {α : Type} [Fintype ι] [LinearOrder α] [OrderBot α]
    (ht : ι → α) (pairRank : ι → ι → α)

theorem offsets_mid {η : ι} (hy : y η ≠ 0) (hs : side η = some true)
    (small : rank ht pairRank (active (offsets side B y)) < ht η)
    (bm : MidRule ht pairRank B) :
    ∀ u ∈ offsets side B y, ∀ v ∈ offsets side B y, mid u v ∈ offsets side B y := by
  intro u hu v hv
  constructor
  · intro i hi
    simp only [mid,hu.1 i hi,hv.1 i hi,add_zero,zero_div]
  · rw [← translated_mid]
    have sub : nz (y+u-(y+v)) ⊆ active (offsets side B y) := by
      intro i hi
      by_contra hn
      have zu : u i = 0 := by
        by_contra h
        exact hn (mem_active.mpr ⟨u,hu,h⟩)
      have zv : v i = 0 := by
        by_contra h
        exact hn (mem_active.mpr ⟨v,hv,h⟩)
      exact mem_nz.mp hi (by simp [zu,zv])
    apply bm _ hu.2 _ hv.2
    have ne : (y+u) η ≠ 0 := by
      rw [Pi.add_apply,hu.1 η (by simp [hs]),add_zero]
      exact hy
    exact (lt_of_le_of_lt (rank_mono ht pairRank sub) small).trans_le
      (Finset.le_sup (f := ht) (mem_nz.mpr ne))

theorem initial_mid_of_positive (sym : ∀ v ∈ A ∪ B, -v ∈ A ∪ B)
    (pure : MidRule ht pairRank (A ∪ B))
    (pos : ∀ z ∈ dyHull (insert x (offsets side B y)),
      ∀ v ∈ initialSpectrum A B x y side, trigger ht pairRank (y+z) v →
      mid (y+z) v ∈ initialSpectrum A B x y side) :
    MidRule ht pairRank (initialSpectrum A B x y side) := by
  have both : ∀ z ∈ dyHull (insert x (offsets side B y)), ∀ u,
      u = y+z ∨ u = -(y+z) → ∀ v ∈ initialSpectrum A B x y side,
      trigger ht pairRank u v → mid u v ∈ initialSpectrum A B x y side := by
    rintro z hz u (rfl|rfl) v hv h
    · exact pos z hz v hv h
    · have dual := trigger_neg ht pairRank _ _ h
      rw [neg_neg] at dual
      have closed := initial_neg side A B x y sym
      have mem := closed _ (pos z hz _ (closed v hv) dual)
      rw [show mid (-(y+z)) v = -mid (y+z) (-v) by
        funext i
        simp only [mid,Pi.neg_apply]
        ring]
      exact mem
  intro u hu v hv h
  rcases hu with ha|⟨z,hz,e⟩
  · rcases hv with hb|⟨z,hz,e⟩
    · exact Or.inl (pure u ha v hb h)
    · rw [show mid u v = mid v u by funext i; simp only [mid,add_comm]]
      exact both z hz v e u (Or.inl ha) (trigger_flip ht pairRank _ _ h)
  · exact both z hz u e v hv h

#print axioms offsets_mid
#print axioms initial_mid_of_positive
end E949.Ranked

