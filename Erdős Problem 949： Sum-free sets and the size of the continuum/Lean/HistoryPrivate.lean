import HistoryNew

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {ι ν α : Type} [LinearOrder α] [OrderBot α] [Fintype ν]
    {ht : ν → α} {rk : ν → ν → α} {S U : Set (ν → ℚ)}
    {q d t : ν → ℚ} {k : ν} {c : ℚ} {side : ν → Option Bool}

theorem offsets_side (h : OrientedPair ht rk S U q d k c)
    (cross : ∀ i j, low ht rk i j k → together (side i) (side j)) :
    ∃ b : Bool, ∀ i ∈ active U, side i ≠ some (!b) := by
  by_cases left : ∃ i ∈ active U, side i = some false
  · obtain ⟨i,hi,si⟩ := left
    refine ⟨false, ?_⟩
    intro j hj sj
    have sub : ({i,j} : Finset ν) ⊆ active U := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact hi
      · exact hj
    have he := cross i j (lt_of_le_of_lt (rank_mono ht rk sub) h.small)
    simp [together,si,sj] at he
  · exact ⟨true, fun i hi e => left ⟨i,hi,e⟩⟩

/-- The new point occurs in at least one test. Choose b so that all the
    offsets are on side b. Every old test is then supported on the opposite
    side, and offsets contain every private coordinate of the new point
    on side b. -/
theorem private_support (h : OrientedPair ht rk S U q d k c)
    (new : ∃ w ∈ tests q U d, w = t ∨ w = -t)
    (both : ∀ b, ∃ i, side i = some b ∧ t i ≠ 0)
    (old : ∀ w ∈ tests q U d, w ≠ t → w ≠ -t →
      ∀ i j, w i ≠ 0 → w j ≠ 0 → together (side i) (side j))
    (b : Bool) (off : ∀ i ∈ active U, side i ≠ some (!b)) :
    (∀ w ∈ tests q U d, w ≠ t → w ≠ -t →
      ∀ i, side i = some b → w i = 0) ∧
    (∀ i, side i = some b → t i ≠ 0 → i ∈ active U) ∧
    (∀ i, side i = some (!b) → ∀ w ∈ tests q U d, w i ≠ 0 ↔ t i ≠ 0) := by
  obtain ⟨u,hu,sign⟩ := new
  have testEq : ∀ i ∉ active U, ∀ w ∈ tests q U d, w i ≠ 0 ↔ t i ≠ 0 := by
    intro i hi w hw
    refine ((test_common h hi hw).trans (test_common h hi hu).symm).trans ?_
    rcases sign with rfl|rfl <;> simp
  have fixed : ∀ i, side i = some (!b) → ∀ w ∈ tests q U d, w i ≠ 0 ↔ t i ≠ 0 :=
    fun i hi => testEq i (fun a => off i a hi)
  have vanish : ∀ w ∈ tests q U d, w ≠ t → w ≠ -t →
      ∀ i, side i = some b → w i = 0 := by
    intro w hw ne opp i si
    by_contra wn
    obtain ⟨j,sj,tn⟩ := both (!b)
    have e := old w hw ne opp i j wn ((fixed j sj w hw).mpr tn)
    cases b <;> simp [together,si,sj] at e
  refine ⟨vanish,?_,fixed⟩
  intro i si ti
  by_contra out
  obtain ⟨v,hv,ne,opp⟩ := old_exists h t
  exact (testEq i out v hv).mpr ti (vanish v hv ne opp i si)

variable {l r : ι → ν} {left right : (ι → ℚ) → (ν → ℚ)}

theorem Twin.separated (D : Twin l r) {i : ι} (ne : l i ≠ r i) :
    D.side (l i) = some false ∧ D.side (r i) = some true := by
  have a := D.ls i
  have b := D.rs i
  have diff : ¬ together (D.side (l i)) (D.side (r i)) :=
    fun h => ne (D.injective _ _ h ((D.left i).trans (D.right i).symm))
  unfold together at *
  grind

theorem new_both (D : Twin l r) (hl : Relabels l left) (hr : Relabels r right)
    {p : ι → ℚ} {j : ι} (ne : l j ≠ r j) (useJ : p j ≠ 0) :
    ∀ b, ∃ i, D.side i = some b ∧ (left p + right p) i ≠ 0 := by
  have val := twin_values D hl hr p j ne
  have sep := D.separated ne
  intro b
  cases b
  · exact ⟨_,sep.1,by rwa [val.1]⟩
  · exact ⟨_,sep.2,by rwa [val.2]⟩

#print axioms offsets_side
#print axioms private_support
#print axioms new_both
end E949.History
