import Q484.ExtensionsFull.Mask
import Q484.ExtensionsFull.Upper
import Q484.ExtensionsFull.Extract

namespace Q484.ExtensionsFull
open Q484.HeightGrid Q484.Criterion Q484.Tensor Q484.Spectral Q484.Upper Q484.Smooth Real
open scoped Classical
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

theorem register_mask {I H T : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    {A ρ r t digits m n N ℓ : ℕ} {B : ℝ} (hrepeat : 0 < r) {U : ℝ} {Γ : Type*} [Nonempty Γ]
    (family : StationFamily (m*ℓ) U Γ) (c aux : ℝ)
    (lower : ∀ p q r v, cartesianLength q r ≤ family.Δ {p,q,r,v})
    (tree : ∀ p q r v, family.Δ {p,q,r,v} ≤
      cartesianLength p q + cartesianLength q r + cartesianLength r v)
    (extn : family.localExtension) (wires : family.wireValues)
    (hc : c ≤ U) (hc₀ : 0 ≤ c) (haux₀ : 0 ≤ aux)
    (hcard : (Fintype.card (Fin r × I) : ℝ) ≤ exp (c * log 2))
    (haux : (Fintype.card (Fin (packingBound A r (m*ℓ)) × H) : ℝ) ≤ exp (aux * log 2))
    (hrank : (ρ : ℝ) ≤ (Fintype.card (Fin r × I) : ℝ) *
      Fintype.card (Fin (packingBound A r (m*ℓ)) × H) * (U ^ 500)⁻¹)
    (budget : ℝ) (hC : 1 ≤ budget) (hB : budget + 2 / (2 : ℝ)^digits ≤ B)
    (hd : budget ≤ 2^digits) (good : T → Prop) (Y : T → SliceArray n m N ℓ ℂ)
    (h : ∀ k, good k → RegisterModel H I n m N ℓ A digits ρ B budget 0 (Y k)) :
    let σ := EntryLabels Unit digits B
    let State := Fin A × (I × H)
    let Endpt := EndIndex (m*ℓ) (Fintype.card (sliceData n m N ℓ))
    ∃ mainBlock : T → (Fin (m*ℓ) → Fin 2) → ℕ → Matrix State State σ,
    ∃ rowFactor : T → (Fin (m*ℓ) → Fin 2) → ℕ → Matrix State (Fin ρ) σ,
    ∃ colFactor : T → (Fin (m*ℓ) → Fin 2) → ℕ → Matrix (Fin ρ) State σ,
    ∃ rightEnd : T → Matrix State Endpt σ,
    ∃ leftEnd : T → Matrix Endpt State σ,
    ∃ z : σ → ℂ,
    (∀ i b, entryMask i = some b → z i = if b then 1 else 0) ∧
    (∀ i, ‖z i‖ + 2 / (2 : ℝ)^digits ≤ B) ∧ (∀ i, ‖z i‖ ≤ 2^digits) ∧
    (∀ (k : T) (j : SliceSlot n m N ℓ), good k →
      ((leftEnd k).map z * gaugeProduct (fun i =>
        (mainBlock k (sliceWord n m N ℓ j) i).map z +
        (rowFactor k (sliceWord n m N ℓ j) i).map z *
        (colFactor k (sliceWord n m N ℓ j) i).map z) (m*ℓ) * (rightEnd k).map z)
        (sliceOutput n m N ℓ j) (sliceInput n m N ℓ j) = Y k j.1 j.2) ∧
    ∀ (b : planeImage family.chain (Fintype.card (sliceData n m N ℓ)) t) k (z : σ → ℂ),
      (∀ i x, entryMask i = some x → z i = if x then 1 else 0) →
      (imageSystem family.chain (Fintype.card (sliceData n m N ℓ)) t b).value (siteBasis (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)
        (chainOutput (fun w i => (mainBlock k w i).map z +
          (rowFactor k w i).map z * (colFactor k w i).map z)
          ((rightEnd k).map z) ((leftEnd k).map z)) ≤
        exp ((t * ∑ i : Fin ((m*ℓ)+1), edgeExpense (m*ℓ) (stationAbscissa (m*ℓ) U) U c aux i.val) *
          log 2 / family.scale) := by
  intro σ State Endpt
  obtain ⟨blocks,change,right,left,hblocks,hchange,hbound,hright,hleft,hmatrix⟩ :=
    extract_all good Y (by linarith) (by linarith) h
  let target := fun k (j : SliceSlot n m N ℓ) =>
    (left k * gaugeProduct (fun i =>
      let letter := chainLetter (sliceWord n m N ℓ j) i
      assignedBlocks (repeatedInput I (blocks k i letter)) + change k i letter)
      (m*ℓ) * right k) (sliceOutput n m N ℓ j) (sliceInput n m N ℓ j)
  obtain ⟨D,P,Q,R,L,z,hm,hz,hr,he,upper⟩ :=
    actualMask I H A ρ t r digits B budget hC hB hd target blocks change right left
      hblocks hchange hbound hright hleft (fun _ _ => rfl)
  exact ⟨D,P,Q,R,L,z,hm,hz,hr,fun k j hk => (he k j).trans (hmatrix k j hk),
    stationUpper (I := I) (H := H) (A := A) (ρ := ρ) (t := t) (digits := digits)
      (B := B) (d := Fintype.card (sliceData n m N ℓ)) hrepeat family c aux
      lower tree extn wires hc hc₀ haux₀ hcard haux hrank D P Q R L upper⟩

end Q484.ExtensionsFull
