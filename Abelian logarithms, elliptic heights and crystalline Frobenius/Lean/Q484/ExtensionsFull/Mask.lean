import Q484.Criterion.LabelledChain
import Q484.Criterion.EntryFactors
import Q484.Criterion.SlicePosition

namespace Q484.ExtensionsFull
open Q484.Criterion Q484.Spectral Q484.Smooth Q484.Tensor Real
open scoped Classical

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- A single assignment encodes the whole family. Factors are chosen once per
term, station and letter, before choosing the word or the spectral test. -/
theorem actualMask {H m N s : ℕ} {T : Type}
    (Rep Core : Type) [Fintype Rep] [DecidableEq Rep] [Fintype Core] [DecidableEq Core]
    (copies width t repeatFactor digits : ℕ) (B C : ℝ)
    (hC : 1 ≤ C) (hB : C + 2 / (2 : ℝ)^digits ≤ B) (hd : C ≤ 2^digits)
    (target : T → SliceSlot H m N s → ℂ)
    (blocks : T → ℕ → Fin 2 → Fin copies → Matrix Core Core ℂ)
    (change : T → ℕ → Fin 2 → Matrix (Fin copies × (Rep × Core)) (Fin copies × (Rep × Core)) ℂ)
    (right : T → Matrix (Fin copies × (Rep × Core))
      (EndIndex (m*s) (Fintype.card (sliceData H m N s))) ℂ)
    (left : T → Matrix (EndIndex (m*s) (Fintype.card (sliceData H m N s)))
      (Fin copies × (Rep × Core)) ℂ)
    (hc : ∀ k j b h i l, EntryRange digits B (blocks k j b h i l))
    (hr : ∀ k j b, (change k j b).rank ≤ width)
    (hm : ∀ k j b i l, ‖change k j b i l‖ ≤ C)
    (hright : ∀ k i l, EntryRange digits B (right k i l))
    (hleft : ∀ k i l, EntryRange digits B (left k i l))
    (hmatrix : ∀ (k : T) (j : SliceSlot H m N s),
      (left k * gaugeProduct (fun i =>
        let letter := chainLetter (sliceWord H m N s j) i
        assignedBlocks (repeatedInput Rep (blocks k i letter)) + change k i letter)
        (m*s) * right k) (sliceOutput H m N s j) (sliceInput H m N s j) = target k j) :
    let σ := EntryLabels Unit digits B
    let State := Fin copies × (Rep × Core)
    let Endpt := EndIndex (m*s) (Fintype.card (sliceData H m N s))
    ∃ mainBlock : T → (Fin (m*s) → Fin 2) → ℕ → Matrix State State σ,
    ∃ rowFactor : T → (Fin (m*s) → Fin 2) → ℕ → Matrix State (Fin width) σ,
    ∃ colFactor : T → (Fin (m*s) → Fin 2) → ℕ → Matrix (Fin width) State σ,
    ∃ rightEnd : T → Matrix State Endpt σ,
    ∃ leftEnd : T → Matrix Endpt State σ,
    ∃ z : σ → ℂ,
    (∀ i b, entryMask i = some b → z i = if b then 1 else 0) ∧
    (∀ i, ‖z i‖ + 2 / (2 : ℝ)^digits ≤ B) ∧ (∀ i, ‖z i‖ ≤ 2^digits) ∧
    (∀ (k : T) (j : SliceSlot H m N s),
      ((leftEnd k).map z * gaugeProduct (fun i =>
        (mainBlock k (sliceWord H m N s j) i).map z +
        (rowFactor k (sliceWord H m N s j) i).map z *
        (colFactor k (sliceWord H m N s j) i).map z) (m*s) * (rightEnd k).map z)
        (sliceOutput H m N s j) (sliceInput H m N s j) = target k j) ∧
    ∀ k (z : σ → ℂ), (∀ i b, entryMask i = some b → z i = if b then 1 else 0) →
    ∀ (hr : 0 < repeatFactor) (a base : ℝ) (ha : 0 < a) (hb : 0 ≤ base)
    (φ : ((∀ i, siteBasis (m*s) (Fintype.card (sliceData H m N s)) t i) → ℂ) → ℝ) (hn : ∀ T, 0 ≤ φ T)
    (χ : ∀ n : ℕ, ((∀ i, Fin n → siteBasis (m*s) (Fintype.card (sliceData H m N s)) t i) → ℂ) → ℝ)
    (ψ : ∀ n : ℕ, ((∀ i, Fin (n * (t*(m*s)*((repeatFactor-1)^2)) + 1) × (Fin n → siteBasis (m*s) (Fintype.card (sliceData H m N s)) t i)) → ℂ) → ℝ)
    (mult : ∀ n T, χ n (sitePower n T) = (φ T) ^ n)
    (mono : ∀ n (A : ∀ i, Matrix (Fin n → siteBasis (m*s) (Fintype.card (sliceData H m N s)) t i)
      (Fin (n * (t*(m*s)*((repeatFactor-1)^2)) + 1) × (Fin n → siteBasis (m*s) (Fintype.card (sliceData H m N s)) t i)) ℂ) V, χ n (contractSites A V) ≤ ψ n V)
    (add : ∀ n U, ψ n (blockTensor U) = ∑ j, χ n (U j))
    (nonneg : ∀ n T, 0 ≤ χ n T)
    (scalar : ∀ n (c : ℂ) T, χ n (c • T) ≤ χ n T)
    (bound : ∀ (U : (Fin (m*s) → Fin 2) → ℕ →
        Matrix (Fin (packingBound copies repeatFactor (m*s)) × Core) (Fin (packingBound copies repeatFactor (m*s)) × Core) ℂ)
      (D : (Fin (m*s) → Fin 2) → ℕ → Matrix (gaugeRepeatState Rep Core copies repeatFactor (m*s)) (gaugeRepeatState Rep Core copies repeatFactor (m*s)) ℂ)
      (R' : Matrix (gaugeRepeatState Rep Core copies repeatFactor (m*s)) (EndIndex (m*s) (Fintype.card (sliceData H m N s))) ℂ)
      (L' : Matrix (EndIndex (m*s) (Fintype.card (sliceData H m N s))) (gaugeRepeatState Rep Core copies repeatFactor (m*s)) ℂ),
      (∀ (i : Fin (m*s)) (w w' : Fin (m*s) → Fin 2), w i = w' i →
        U w i.val = U w' i.val ∧ D w i.val = D w' i.val) →
      (∀ w (i : Fin (m*s)), (D w i.val).rank ≤ width) →
      φ (chainOutput (fun w j => Matrix.kronecker (1 : Matrix (Fin repeatFactor × Rep) (Fin repeatFactor × Rep) ℂ)
        (U w j) + D w j) R' L') ≤ exp (base * log 2 / a)),
    φ (chainOutput (fun w i => (mainBlock k w i).map z +
      (rowFactor k w i).map z * (colFactor k w i).map z) ((rightEnd k).map z) ((leftEnd k).map z))
      ≤ exp (base * log 2 / a) := by
  intro σ State Endpt
  obtain ⟨rows,cols,he,hp,hq⟩ := stationEntryFactors (fun _ : Unit => change)
    (fun _ => hr) (fun _ => hm) hC hB hd
  obtain ⟨D,P,Q,R,A,assign,upper⟩ := labelledChain (I := Rep) (H := Core)
    (s := m*s) (d := Fintype.card (sliceData H m N s)) (A := copies) (ρ := width)
    t repeatFactor digits B ((add_le_add hC le_rfl).trans hB)
    (fun _ : Unit => blocks) rows cols (fun _ => right) (fun _ => left)
    (fun _ => hc) hp hq (fun _ => hright) (fun _ => hleft)
  obtain ⟨z,hz,hb,hdig,hprod⟩ := assign ()
  refine ⟨D,P,Q,R,A,z,hz,hb,hdig,?_,upper⟩
  intro k j
  have eq := hprod k (sliceWord H m N s j)
  simp only [he] at eq
  exact (congrArg (fun M => M (sliceOutput H m N s j) (sliceInput H m N s j)) eq).trans
    (hmatrix k j)

end Q484.ExtensionsFull
