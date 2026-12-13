import HistoryRootHit
import HistoryLemmaThree

namespace E949.External
open E949.Restriction E949.Restriction.Padding E949.Ranked E949.History
open scoped Classical
noncomputable section
variable {ι α : Type} [LinearOrder α] [OrderBot α] {P Q : Piece ι}
    {K : Data ι α} {f : ↥P.coords → ↥Q.coords}
    {send : (↥P.coords → ℚ) → (↥Q.coords → ℚ)}
    {x y : ι → ℚ} {ξ ζ : ι} {R : Finset ι}

structure CrossSeed (K : Data ι α) (P Q : Piece ι) (x y : ι → ℚ)
    (ξ ζ : ι) (R : Finset ι) : Prop where
  left : ξ ∈ P.coords \ Q.coords
  right : ζ ∈ Q.coords \ P.coords
  useLeft : x ξ ≠ 0
  useRight : y ζ ≠ 0
  root : P.coords ∩ Q.coords ⊆ (↑R : Set ι)
  low : rank K.ht K.pair R < K.ht ξ
  higher : ∀ i ∈ P.coords, K.ht i < K.ht ζ
  strong : ∀ j ∈ Q.coords \ P.coords, ∀ k ∈ Q.coords, K.ht k ≤ K.pair ξ j
  cover : ∀ i ∈ P.coords ∩ Q.coords, i ∈ K.closure ξ ζ

theorem Mirror.hasTwin (m : Mirror K P Q f send) (clear : Clear K P Q) (high : High K P Q) :
    Nonempty (Twin (inL P Q) (inR P Q ∘ f)) := by
  apply twin_exists (m.copy clear high)
  intro z
  rcases (show z.val ∈ P.coords ∪ Q.coords from z.property) with hz|hz
  · exact Or.inl ⟨⟨z.val,hz⟩,Subtype.ext rfl⟩
  · obtain ⟨i,hi⟩ := m.onto (⟨z.val,hz⟩ : ↥Q.coords)
    exact Or.inr ⟨i,congrArg (inR P Q) hi⟩

theorem Mirror.side_iff (m : Mirror K P Q f send) (D : Twin (inL P Q) (inR P Q ∘ f))
    (i : ↥(combine P Q).coords) :
    (D.side i ≠ some true ↔ i.val ∈ P.coords) ∧
    (D.side i ≠ some false ↔ i.val ∈ Q.coords) := by
  have memL : i ∈ Set.range (inL P Q) ↔ i.val ∈ P.coords := by
    constructor
    · rintro ⟨j,rfl⟩
      exact j.property
    · exact fun h => ⟨⟨i.val,h⟩,Subtype.ext rfl⟩
  have memR : i ∈ Set.range (inR P Q ∘ f) ↔ i.val ∈ Q.coords := by
    constructor
    · rintro ⟨j,rfl⟩
      exact (f j).property
    · intro h
      obtain ⟨j,hj⟩ := m.onto (⟨i.val,h⟩ : ↥Q.coords)
      exact ⟨j,congrArg (inR P Q) hj⟩
  rw [← memL,← memR]
  constructor
  · constructor
    · intro ne
      refine ⟨_, D.onL i ?_⟩
      cases e : D.side i with
      | none => exact Or.inl rfl
      | some b => cases b <;> simp_all [together]
    · rintro ⟨j,rfl⟩ e
      have h := D.ls j
      simp [together,e] at h
  · constructor
    · intro ne
      refine ⟨_, D.onR i ?_⟩
      cases e : D.side i with
      | none => exact Or.inl rfl
      | some b => cases b <;> simp_all [together]
    · rintro ⟨j,rfl⟩ e
      have h := D.rs j
      change D.side (inR P Q (f j)) = some false at e
      simp [together,e] at h

theorem Mirror.side_root (m : Mirror K P Q f send) (D : Twin (inL P Q) (inR P Q ∘ f))
    (i : ↥(combine P Q).coords) (h : D.side i = none) : i.val ∈ P.coords ∩ Q.coords :=
  ⟨(m.side_iff D i).1.mp (by simp [h]),(m.side_iff D i).2.mp (by simp [h])⟩

theorem Mirror.external_seed (m : Mirror K P Q f send) (D : Twin (inL P Q) (inR P Q ∘ f))
    (s : CrossSeed K P Q x y ξ ζ R)
    (hx : Supported P.coords x) (hy : Supported Q.coords y)
    (correspond : send (pull Subtype.val x) = pull Subtype.val y) :
    let Y := frame K (combine P Q)
    @Seed α Y.coord _ _ Y.finite Y.ht Y.pair Y.closure D.side
      (pad P (combine P Q) (pull Subtype.val x))
      (pad Q (combine P Q) (send (pull Subtype.val x)))
      (inL P Q ⟨ξ,s.left.1⟩) (inR P Q ⟨ζ,s.right.1⟩) := by
  intro Y
  letI : Fintype ↥(combine P Q).coords := (combine P Q).finite.fintype
  have subL : P.coords ⊆ (combine P Q).coords := Set.subset_union_left
  have subR : Q.coords ⊆ (combine P Q).coords := Set.subset_union_right
  rw [correspond,pad_supported subL x hx,pad_supported subR y hy]
  have l : D.side (inL P Q ⟨ξ,s.left.1⟩) = some false := by
    by_contra hn
    exact s.left.2 ((m.side_iff D _).2.mp hn)
  have r : D.side (inR P Q ⟨ζ,s.right.1⟩) = some true := by
    by_contra hn
    exact s.right.2 ((m.side_iff D _).1.mp hn)
  refine ⟨l,r,s.useLeft,s.useRight,?_,?_,?_,?_⟩
  · have sub : (rootCoords D.side).image (Subtype.val : ↥(combine P Q).coords → ι) ⊆ R := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      exact s.root (m.side_root D j (Finset.mem_filter.mp hj).2)
    have eq := rank_subtype K (combine P Q) (rootCoords D.side)
    exact lt_of_le_of_lt (eq.symm.le.trans (global_rank_mono K sub)) s.low
  · intro i hi
    have mem : inR P Q ⟨ζ,s.right.1⟩ ∈ nz (pull (Subtype.val : ↥(combine P Q).coords → ι) y) :=
      mem_nz.mpr s.useRight
    exact (s.higher _ ((m.side_iff D i).1.mp hi)).trans_le (Finset.le_sup (f := Y.ht) mem)
  · intro j hj k
    have b : j.val ∈ Q.coords \ P.coords :=
      ⟨(m.side_iff D j).2.mp (by simp [hj]),fun h => (m.side_iff D j).1.mpr h hj⟩
    rcases (show k.val ∈ P.coords ∪ Q.coords from k.property) with hk|hk
    · exact ((s.higher _ hk).le.trans (s.strong _ b _ s.right.1))
    · exact s.strong _ b _ hk
  · intro i hi
    exact s.cover _ (m.side_root D i hi)

#print axioms Mirror.external_seed
end
end E949.External
