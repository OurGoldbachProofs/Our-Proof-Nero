import HistoryNewGeometry

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {α σ : Type} [LinearOrder α] [OrderBot α] {X Y : Frame α}
    {l r : X.coord → Y.coord}
    {left right : (X.coord → ℚ) → (Y.coord → ℚ)}


theorem test_scalar {ι : Type} [Fintype ι]
    {ht : ι → α} {rk : ι → ι → α} {S U : Set (ι → ℚ)}
    {q d w : ι → ℚ} {k : ι} {c : ℚ}
    (h : OrientedPair ht rk S U q d k c) (hw : w ∈ tests q U d) :
    ∃ a : ℚ, a ≠ 0 ∧ ∀ i ∉ active U, w i = a * q i := by
  rcases hw with rfl|⟨u,hu,rfl⟩
  · exact ⟨c,h.pos.ne',h.outside⟩
  · refine ⟨1,one_ne_zero,?_⟩
    intro i hi
    have zu : u i = 0 := by
      by_contra n
      exact hi (mem_active.mpr ⟨u,hu,n⟩)
    rw [Pi.add_apply,zu,add_zero,one_mul]

theorem test_ratio {ι : Type} [Fintype ι]
    {ht : ι → α} {rk : ι → ι → α} {S U : Set (ι → ℚ)}
    {q d w t : ι → ℚ} {k : ι} {c : ℚ}
    (h : OrientedPair ht rk S U q d k c) (hw : w ∈ tests q U d)
    (new : ∃ z ∈ tests q U d, z = t ∨ z = -t) :
    ∃ a : ℚ, a ≠ 0 ∧ ∀ i ∉ active U, w i = a * t i := by
  obtain ⟨z,hz,sign⟩ := new
  obtain ⟨a,na,pa⟩ := test_scalar h hw
  obtain ⟨b,nb,pb⟩ := test_scalar h hz
  have eq : ∀ i ∉ active U, w i = (a/b) * z i := by
    intro i hi
    rw [pa i hi,pb i hi,← mul_assoc,div_mul_cancel₀ _ nb]
  rcases sign with rfl|rfl
  · exact ⟨_,div_ne_zero na nb,eq⟩
  · refine ⟨-(a/b),neg_ne_zero.mpr (div_ne_zero na nb),?_⟩
    intro i hi
    rw [eq i hi,Pi.neg_apply,mul_neg,neg_mul]

theorem old_lift_values (D : Twin l r) (hl : Relabels l left) (hr : Relabels r right)
    {w : Y.coord → ℚ} (old : w ∈ left '' X.spectrum ∪ right '' X.spectrum) :
    ∃ v ∈ X.spectrum,
      (∀ a, w a ≠ 0 → v (D.fold a) = w a) ∧
      (∀ a, l a = r a → v a = w (l a)) ∧
      (∀ a, v a ≠ 0 → ∃ i, D.fold i = a ∧ w i ≠ 0) := by
  rcases old with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
  · refine ⟨v,hv,?_,fun a _ => (hl.1 _ _).symm,?_⟩
    · intro a ne
      have ha : a ∈ Set.range l := by by_contra n; exact ne (hl.2 _ _ n)
      obtain ⟨i,rfl⟩ := ha
      rw [D.left,hl.1]
    · intro a ha
      exact ⟨l a,D.left _,by rwa [hl.1]⟩
  · refine ⟨v,hv,?_,?_,?_⟩
    · intro a ne
      have ha : a ∈ Set.range r := by by_contra n; exact ne (hr.2 _ _ n)
      obtain ⟨i,rfl⟩ := ha
      rw [D.right,hr.1]
    · intro a ha
      rw [ha,hr.1]
    · intro a ha
      exact ⟨r a,D.right _,by rwa [hr.1]⟩

theorem joined_value (D : Twin l r) (hl : Relabels l left) (hr : Relabels r right)
    (p : X.coord → ℚ) (a : Y.coord) :
    (left p + right p) a ≠ 0 ↔ p (D.fold a) ≠ 0 := by
  by_cases eq : l (D.fold a) = r (D.fold a)
  · have e : l (D.fold a) = a := (D.cover a).elim id (fun h => eq.trans h)
    have f := eq.symm.trans e
    have h1 := hl.1 p (D.fold a)
    have h2 := hr.1 p (D.fold a)
    rw [e] at h1
    rw [f] at h2
    rw [Pi.add_apply,h1,h2,← two_mul,mul_ne_zero_iff]
    exact and_iff_right (by norm_num)
  · have vals := twin_values D hl hr p (D.fold a) eq
    rcases D.cover a with e|e
    · rw [e] at vals
      rw [vals.1]
    · rw [e] at vals
      rw [vals.2]

theorem low_fold (D : Twin l r) {level : α}
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure True level)
    (bl : Branch X Y Set.univ l) (br : Branch X Y Set.univ r)
    {U : Set (Y.coord → ℚ)} {k : Y.coord}
    (small : rank Y.ht Y.pair (active U) < Y.ht k)
    (a b : Y.coord) (ha : a ∈ active U) (hb : b ∈ active U) :
    low X.ht X.pair (D.fold a) (D.fold b) (D.fold k) := by
  have h : low Y.ht Y.pair a b k := by
    have sub : ({a,b} : Finset Y.coord) ⊆ active U := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact ha
      · exact hb
    exact lt_of_le_of_lt (rank_mono _ _ sub) small
  apply copy_comparison D.fold D.side True Y.ht
    (fun i j => rank Y.ht Y.pair {i,j}) (low X.ht X.pair) _ (D.equal_height T)
    a b k h (ranked_cross D T a b k h (Or.inl trivial)) (Or.inl trivial) (Or.inl trivial)
  intro s i j u hi hj hu hl
  cases s with
  | false =>
    apply (bl.comparison (D.fold u) (Set.mem_univ _) {D.fold i,D.fold j}
      (fun _ _ => Set.mem_univ _)).mpr
    simpa only [Finset.image_insert,Finset.image_singleton,D.onL i hi,D.onL j hj,D.onL u hu] using hl
  | true =>
    apply (br.comparison (D.fold u) (Set.mem_univ _) {D.fold i,D.fold j}
      (fun _ _ => Set.mem_univ _)).mpr
    simpa only [Finset.image_insert,Finset.image_singleton,D.onR i hi,D.onR j hj,D.onR u hu] using hl

#print axioms low_fold
#print axioms test_ratio
end E949.History
