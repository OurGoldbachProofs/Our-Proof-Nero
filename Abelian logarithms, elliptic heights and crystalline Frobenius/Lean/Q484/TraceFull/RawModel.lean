import Q484.Criterion.RegisterModel

namespace Q484.TraceFull
open Q484.General Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Matrix

/-- The witness is fixed before the dyadic precision and rounding radius
are chosen. Its block, correction and endpoint entries share one bound. -/
def RawModel (Core Rep : Type) [Fintype Core] [DecidableEq Core]
    [Fintype Rep] [DecidableEq Rep] (H m N s copies width : ℕ)
    (budget tolerance : ℝ)
    (sample : Matrix (sliceWords m s × sliceEndpoint H m N s) (sliceEndpoint H m N s) ℂ) : Prop :=
  let ι := Fin copies × (Rep × Core)
  let Endpt := EndIndex (m*s) (Fintype.card (sliceData H m N s))
  ∃ (blocks : ℕ → Fin 2 → Fin copies → Matrix Core Core ℂ)
    (change : ℕ → Fin 2 → Matrix ι ι ℂ)
    (right : Matrix ι Endpt ℂ)
    (left : Matrix Endpt ι ℂ)
    (model : Matrix (sliceWords m s × sliceEndpoint H m N s) (sliceEndpoint H m N s) ℂ),
    (∀ j b h i l, ‖blocks j b h i l‖ ≤ budget) ∧
    (∀ j b, (change j b).rank ≤ width) ∧
    (∀ j b i l, ‖change j b i l‖ ≤ budget) ∧
    (∀ i l, ‖right i l‖ ≤ budget) ∧
    (∀ i l, ‖left i l‖ ≤ budget) ∧
    (∀ i l, ‖sample i l - model i l‖ ≤ tolerance) ∧
    ∀ (j : SliceSlot H m N s),
      (left * gaugeProduct (fun i =>
        let letter := chainLetter (sliceWord H m N s j) i
        assignedBlocks (repeatedInput Rep (blocks i letter)) + change i letter) (m*s) * right)
        (sliceOutput H m N s j) (sliceInput H m N s j) = model j.1 j.2

theorem rawModel_register {Core Rep : Type} [Fintype Core] [DecidableEq Core]
    [Fintype Rep] [DecidableEq Rep] {H m N s copies digits width : ℕ}
    {B budget tolerance : ℝ}
    {sample : Matrix (sliceWords m s × sliceEndpoint H m N s) (sliceEndpoint H m N s) ℂ}
    (hB : budget + 2 / (2 : ℝ)^digits ≤ B) (hd : budget ≤ (2 : ℝ)^digits)
    (model : RawModel Core Rep H m N s copies width budget tolerance sample) :
    RegisterModel Core Rep H m N s copies digits width B budget tolerance sample := by
  obtain ⟨blocks,change,right,left,Y,hblocks,hrank,hchange,hr,hl,herr,hY⟩ := model
  have range {z : ℂ} (hz : ‖z‖ ≤ budget) : EntryRange digits B z :=
    ⟨(add_le_add hz le_rfl).trans hB, hz.trans hd⟩
  exact ⟨blocks,change,right,left,Y,fun j b h i l => range (hblocks j b h i l),
    hrank,hchange,fun i l => range (hr i l),fun i l => range (hl i l),herr,hY⟩

end Q484.TraceFull
