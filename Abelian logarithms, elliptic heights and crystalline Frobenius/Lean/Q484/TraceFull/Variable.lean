import Q484.ExtensionsFull.Ready
import Q484.TraceFull.Pack

namespace Q484.TraceFull
open Q484.ExtensionsFull Q484.HeightGrid Q484.Criterion Q484.Tensor Q484.Spectral Q484.Upper Q484.Smooth Real
open scoped Classical
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

theorem variable_mask {T I' J' : Type} {I H : T → Type}
    [Fintype I'] [DecidableEq I'] [Fintype J']
    [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    [∀ k, Fintype (H k)] [∀ k, DecidableEq (H k)]
    {A ρ r : T → ℕ} {t digits m n N ℓ : ℕ} {B : ℝ}
    (hrepeat : ∀ k, 0 < r k) {U : ℝ} {Γ : Type*} [Nonempty Γ]
    (family : StationFamily (m*ℓ) U Γ) (c aux : T → ℝ)
    (lower : ∀ p q r v, cartesianLength q r ≤ family.Δ {p,q,r,v})
    (tree : ∀ p q r v, family.Δ {p,q,r,v} ≤
      cartesianLength p q + cartesianLength q r + cartesianLength r v)
    (extn : family.localExtension) (wires : family.wireValues)
    (hc : ∀ k, c k ≤ U) (hc₀ : ∀ k, 0 ≤ c k) (haux₀ : ∀ k, 0 ≤ aux k)
    (hcard : ∀ k, (Fintype.card (Fin (r k) × I k) : ℝ) ≤ exp (c k * log 2))
    (haux : ∀ k, (Fintype.card (Fin (packingBound (A k) (r k) (m*ℓ)) × H k) : ℝ) ≤ exp (aux k * log 2))
    (hrank : ∀ k, (ρ k : ℝ) ≤ (Fintype.card (Fin (r k) × I k) : ℝ) *
      Fintype.card (Fin (packingBound (A k) (r k) (m*ℓ)) × H k) * (U ^ 500)⁻¹)
    (budget : ℝ) (hC : 1 ≤ budget) (hB : budget + 2 / (2 : ℝ)^digits ≤ B)
    (hd : budget ≤ 2^digits) (good : T → Prop) (Y : T → SliceArray n m N ℓ ℂ)
    (h : ∀ k, good k → RegisterModel (H k) (I k) n m N ℓ (A k) digits (ρ k) B budget 0 (Y k))
    (e : ∀ k, (Fin (A k) × (I k × H k)) ↪ I') (f : ∀ k, Fin (ρ k) ↪ J')
    (base : ℝ) (hbase : ∀ k, t * ∑ i : Fin ((m*ℓ)+1),
      edgeExpense (m*ℓ) (stationAbscissa (m*ℓ) U) U (c k) (aux k) i.val ≤ base) :
    let σ := Bool ⊕ Σ _ : T, EntryLabels Unit digits B
    let mask := unionMask (fun _ : T => (entryMask : EntryLabels Unit digits B → Option Bool))
    let Endpt := EndIndex (m*ℓ) (Fintype.card (sliceData n m N ℓ))
    ∃ mainBlock : T → (Fin (m*ℓ) → Fin 2) → ℕ → Matrix I' I' σ,
    ∃ rowFactor : T → (Fin (m*ℓ) → Fin 2) → ℕ → Matrix I' J' σ,
    ∃ colFactor : T → (Fin (m*ℓ) → Fin 2) → ℕ → Matrix J' I' σ,
    ∃ rightEnd : T → Matrix I' Endpt σ,
    ∃ leftEnd : T → Matrix Endpt I' σ,
    ∃ z : σ → ℂ,
    (∀ i b, mask i = some b → z i = if b then 1 else 0) ∧
    (∀ i, ‖z i‖ + 2 / (2 : ℝ)^digits ≤ B) ∧ (∀ i, ‖z i‖ ≤ 2^digits) ∧
    (∀ (k : T) (j : SliceSlot n m N ℓ), good k →
      ((leftEnd k).map z * gaugeProduct (fun i =>
        (mainBlock k (sliceWord n m N ℓ j) i).map z +
        (rowFactor k (sliceWord n m N ℓ j) i).map z *
        (colFactor k (sliceWord n m N ℓ j) i).map z) (m*ℓ) * (rightEnd k).map z)
        (sliceOutput n m N ℓ j) (sliceInput n m N ℓ j) = Y k j.1 j.2) ∧
    ∀ (b : planeImage family.chain (Fintype.card (sliceData n m N ℓ)) t) k (z : σ → ℂ),
      (∀ i x, mask i = some x → z i = if x then 1 else 0) →
      (imageSystem family.chain (Fintype.card (sliceData n m N ℓ)) t b).value (siteBasis (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)
        (chainOutput (fun w i => (mainBlock k w i).map z +
          (rowFactor k w i).map z * (colFactor k w i).map z)
          ((rightEnd k).map z) ((leftEnd k).map z)) ≤
        exp (base * log 2 / family.scale) := by
  intro σ mask Endpt
  let localMask := fun _ : T => (entryMask : EntryLabels Unit digits B → Option Bool)
  have oneNode := fun k : T => register_mask (t := t)
    (I := I k) (H := H k) (A := A k) (ρ := ρ k) (hrepeat k)
    family (c k) (aux k) lower tree extn wires (hc k) (hc₀ k) (haux₀ k)
    (hcard k) (haux k) (hrank k) budget hC hB hd (fun _ : Unit => good k)
    (fun _ => Y k) (fun _ => h k)
  choose D P Q R L z hm hz hr he hu using oneNode
  let D' := fun k => D k ()
  let P' := fun k => P k ()
  let Q' := fun k => Q k ()
  let R' := fun k => R k ()
  let L' := fun k => L k ()
  refine ⟨packD localMask e D', packP localMask e f P', packQ localMask e f Q',
    packR localMask e R', packA localMask e L', unionAssign z,
    unionAssign_mask localMask z hm,
    unionAssign_bound z digits B ((add_le_add hC le_rfl).trans hB) hz,
    unionAssign_range z digits hr, ?_, ?_⟩
  · intro k j hk
    rw [pack_actual localMask e f D' P' Q' R' L' z hm k (sliceWord n m N ℓ j)]
    exact he k () j hk
  · intro b k w hw
    rw [pack_output (t := t) localMask e f D' P' Q' R' L' w hw k]
    refine (hu k b () (w ∘ unionLabel localMask k) (unionMask_pull localMask w hw k)).trans ?_
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hbase k) (Real.log_nonneg (by norm_num))) family.bounds.1.le)

end Q484.TraceFull
