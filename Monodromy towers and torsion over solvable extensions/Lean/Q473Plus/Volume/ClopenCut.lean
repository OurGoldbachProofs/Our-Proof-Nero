import Q473Plus.Volume.ToricAtlas

open scoped Classical

namespace Q473Plus.Volume.Cartier

variable {X : Type} [TopologicalSpace X] {Z : Set X} {Y : Set Z}

/-- The two ambient opens cover the ambient variety. Their intersection
misses the entire thickening, even when the latter is nonreduced. -/
theorem clopen_cover (hz : IsClosed Z) (hy : IsClopen Y) :
    IsOpen (Subtype.val '' Yᶜ : Set X)ᶜ ∧
    IsOpen (Subtype.val '' Y : Set X)ᶜ ∧
    (Subtype.val '' Yᶜ : Set X)ᶜ ∪ (Subtype.val '' Y : Set X)ᶜ = Set.univ ∧
    (Subtype.val '' Yᶜ : Set X)ᶜ ∩ (Subtype.val '' Y : Set X)ᶜ = Zᶜ := by
  have hclosed := hz.isClosedEmbedding_subtypeVal.isClosedMap
  refine ⟨(hclosed _ hy.isOpen.isClosed_compl).isOpen_compl,
    (hclosed _ hy.isClosed).isOpen_compl, ?_, ?_⟩
  · apply Set.eq_univ_of_forall
    intro x
    by_cases hx : x ∈ (Subtype.val '' Y : Set X)
    · left
      obtain ⟨u, hu, rfl⟩ := hx
      rintro ⟨w, hw, he⟩
      exact hw ((Subtype.ext he : w = u).symm ▸ hu)
    · exact Or.inr hx
  · rw [← Set.compl_union, ← Set.image_union, Set.compl_union_self,
      Set.image_univ, Subtype.range_coe]

noncomputable def cutEquation {R : Type} [One R] (onMarkedOpen : Prop) (y : R) : R :=
  if onMarkedOpen then y else 1

theorem cut_ne_zero {R : Type} [CommRing R] [Nontrivial R] (p : Prop)
    {y : R} (hy : y ≠ 0) : cutEquation p y ≠ 0 := by
  unfold cutEquation
  split <;> simp [hy]

/-- If the two frames come from opposite opens then the original
equation is invertible on their intersection. -/
theorem cut_overlap {R : Type} [CommRing R] (p q : Prop) (y z : R)
    (h : Associated y z) (hu : ¬ (p ↔ q) → IsUnit y) :
    Associated (cutEquation p y) (cutEquation q z) := by
  have one (hne : ¬ (p ↔ q)) : Associated 1 y := by
    obtain ⟨u, he⟩ := hu hne
    exact ⟨u, by simpa using he⟩
  by_cases hp : p <;> by_cases hq : q
  · simpa [cutEquation, hp, hq] using h
  · simpa [cutEquation, hp, hq] using (one (by simp [hp, hq])).symm
  · simpa [cutEquation, hp, hq] using (one (by simp [hp, hq])).trans h
  · simp [cutEquation, hp, hq]

theorem cut_pullback {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (p q : Prop) (h : p ↔ q) (y z) (hy : Associated (f y) z) :
    Associated (f (cutEquation p y)) (if q then z else 1) := by
  by_cases hp : p
  · simpa [cutEquation, hp, h.mp hp] using hy
  · simp [cutEquation, hp, mt h.mpr hp]

/-- The centre determines which of the two equations occurs. The
input is the pullback of the uncut coordinate of the base divisor. -/
theorem cut_at_center {R S : Type} [CommRing R] [CommRing S]
    {ι : Type} {ray : Ray} {ε : ℚ} {m : ℕ}
    (C : ToricPatch ray m ε S) (D : BranchData ray ε ι)
    (f : R →+* S) (y : R) (p : Prop) (x : Z)
    (inside : p → x.val ∉ (Subtype.val '' Yᶜ : Set X))
    (outside : ¬p → x.val ∉ (Subtype.val '' Y : Set X))
    (sheets : x ∈ Y ↔ D.selected)
    (base : Associated (f y) C.extracted) :
    Associated (f (cutEquation p y)) (if D.selected then C.extracted else 1) := by
  refine cut_pullback f p D.selected ?_ y C.extracted base
  rw [← sheets]
  constructor
  · intro hp
    by_contra hx
    exact inside hp ⟨x, hx, rfl⟩
  · intro hx
    by_contra hp
    exact outside hp ⟨x, hx, rfl⟩

end Q473Plus.Volume.Cartier
