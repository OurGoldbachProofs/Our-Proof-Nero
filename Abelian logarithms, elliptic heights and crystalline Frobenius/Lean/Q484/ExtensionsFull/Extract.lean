import Q484.ExtensionsFull.Trace

namespace Q484.ExtensionsFull
open Q484.Criterion Q484.Tensor Q484.Smooth Q484.Spectral Q484.Compression
open scoped Classical

variable {Core Rep T : Type} [Fintype Core] [DecidableEq Core] [Fintype Rep] [DecidableEq Rep]
  {H m N s copies digits width : ℕ} {entryBound budget : ℝ}

set_option maxHeartbeats 2200000 in
theorem extract_all (good : T → Prop) (Y : T → SliceArray H m N s ℂ)
    (hb : 2 / (2 : ℝ)^digits ≤ entryBound) (hc : 0 ≤ budget)
    (h : ∀ k, good k →
      RegisterModel Core Rep H m N s copies digits width entryBound budget 0 (Y k)) :
    let State := Fin copies × (Rep × Core)
    let Endpt := EndIndex (m*s) (Fintype.card (sliceData H m N s))
    ∃ (blocks : T → ℕ → Fin 2 → Fin copies → Matrix Core Core ℂ)
      (change : T → ℕ → Fin 2 → Matrix State State ℂ)
      (right : T → Matrix State Endpt ℂ)
      (left : T → Matrix Endpt State ℂ),
      (∀ k j b a i l, EntryRange digits entryBound (blocks k j b a i l)) ∧
      (∀ k j b, (change k j b).rank ≤ width) ∧
      (∀ k j b i l, ‖change k j b i l‖ ≤ budget) ∧
      (∀ k i l, EntryRange digits entryBound (right k i l)) ∧
      (∀ k i l, EntryRange digits entryBound (left k i l)) ∧
      ∀ k (j : SliceSlot H m N s), good k →
        (left k * gaugeProduct (fun i =>
          let letter := chainLetter (sliceWord H m N s j) i
          assignedBlocks (repeatedInput Rep (blocks k i letter)) + change k i letter) (m*s) *
          right k) (sliceOutput H m N s j) (sliceInput H m N s j) = Y k j.1 j.2 := by
  intro State Endpt
  have hz : EntryRange digits entryBound 0 := by
    unfold EntryRange
    rw [norm_zero,zero_add]
    exact ⟨hb,by positivity⟩
  have one (k : T) : RegisterModel Core Rep H m N s copies digits width entryBound budget 0
      (if good k then Y k else 0) := by
    split
    · exact h k ‹good k›
    · refine ⟨0,0,0,0,0,fun _ _ _ _ _ => hz,?_,?_,fun _ _ => hz,fun _ _ => hz,?_,?_⟩
      · simp
      · intro j b i l
        simpa using hc
      · simp
      · simp
  unfold RegisterModel at one
  choose blocks change right left model hblocks hrank hchange hright hleft herr heq using one
  refine ⟨blocks,change,right,left,hblocks,hrank,hchange,hright,hleft,?_⟩
  intro k j hk
  rw [heq k j]
  have hzero := herr k j.1 j.2
  rw [if_pos hk] at hzero
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hzero)).symm

end Q484.ExtensionsFull
