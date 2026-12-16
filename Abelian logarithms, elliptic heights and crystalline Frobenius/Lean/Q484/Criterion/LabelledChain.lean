import Q484.Criterion.LocalMaskTransport
import Q484.Criterion.EntryLabels

namespace Q484.Criterion
open Q484.Spectral Real
open scoped Classical
noncomputable section

variable {s d t A r ρ : ℕ} {I H T α : Type} [Fintype I] [Fintype H]
  [DecidableEq I] [DecidableEq H]

set_option maxHeartbeats 2200000 in
theorem labelledChain (t r : ℕ) (digits : ℕ) (B : ℝ) (hB : 1 + 2 / (2 : ℝ)^digits ≤ B)
    (c : α → T → ℕ → Fin 2 → Fin A → Matrix H H ℂ)
    (P : α → T → ℕ → Fin 2 → Matrix (Fin A × (I × H)) (Fin ρ) ℂ)
    (Q : α → T → ℕ → Fin 2 → Matrix (Fin ρ) (Fin A × (I × H)) ℂ)
    (R : α → T → Matrix (Fin A × (I × H)) (EndIndex s d) ℂ)
    (L : α → T → Matrix (EndIndex s d) (Fin A × (I × H)) ℂ)
    (hc : ∀ a k j b h i l, EntryRange digits B (c a k j b h i l))
    (hp : ∀ a k j b i l, EntryRange digits B (P a k j b i l))
    (hq : ∀ a k j b i l, EntryRange digits B (Q a k j b i l))
    (hright : ∀ a k i l, EntryRange digits B (R a k i l))
    (hleft : ∀ a k i l, EntryRange digits B (L a k i l)) :
    let σ := EntryLabels α digits B
    let State := Fin A × (I × H)
    ∃ mainBlock : T → (Fin s → Fin 2) → ℕ → Matrix State State σ,
    ∃ rowFactor : T → (Fin s → Fin 2) → ℕ → Matrix State (Fin ρ) σ,
    ∃ colFactor : T → (Fin s → Fin 2) → ℕ → Matrix (Fin ρ) State σ,
    ∃ rightEnd : T → Matrix State (EndIndex s d) σ,
    ∃ leftEnd : T → Matrix (EndIndex s d) State σ,
    (∀ a : α, ∃ z : σ → ℂ,
      (∀ i b, entryMask i = some b → z i = if b then 1 else 0) ∧
      (∀ i, ‖z i‖ + 2 / (2 : ℝ)^digits ≤ B) ∧ (∀ i, ‖z i‖ ≤ 2^digits) ∧
      ∀ k w, (leftEnd k).map z * gaugeProduct (fun i => (mainBlock k w i).map z +
        (rowFactor k w i).map z * (colFactor k w i).map z) s * (rightEnd k).map z =
        L a k * gaugeProduct (fun i => assignedBlocks (repeatedInput I (c a k i (chainLetter w i))) +
          P a k i (chainLetter w i) * Q a k i (chainLetter w i)) s * R a k) ∧
    ∀ k (z : σ → ℂ), (∀ i b, entryMask i = some b → z i = if b then 1 else 0) →
    ∀ (hr : 0 < r) (a base : ℝ) (ha : 0 < a) (hb : 0 ≤ base)
    (φ : ((∀ i, siteBasis s d t i) → ℂ) → ℝ) (hn : ∀ T, 0 ≤ φ T)
    (χ : ∀ n : ℕ, ((∀ i, Fin n → siteBasis s d t i) → ℂ) → ℝ)
    (ψ : ∀ n : ℕ, ((∀ i, Fin (n * (t*s*((r-1)^2)) + 1) × (Fin n → siteBasis s d t i)) → ℂ) → ℝ)
    (mult : ∀ n T, χ n (sitePower n T) = (φ T) ^ n)
    (mono : ∀ n (A : ∀ i, Matrix (Fin n → siteBasis s d t i)
      (Fin (n * (t*s*((r-1)^2)) + 1) × (Fin n → siteBasis s d t i)) ℂ) V, χ n (contractSites A V) ≤ ψ n V)
    (add : ∀ n U, ψ n (blockTensor U) = ∑ j, χ n (U j))
    (nonneg : ∀ n T, 0 ≤ χ n T)
    (scalar : ∀ n (c : ℂ) T, χ n (c • T) ≤ χ n T)
    (bound : ∀ (U : (Fin s → Fin 2) → ℕ →
        Matrix (Fin (packingBound A r s) × H) (Fin (packingBound A r s) × H) ℂ)
      (D : (Fin s → Fin 2) → ℕ → Matrix (gaugeRepeatState I H A r s) (gaugeRepeatState I H A r s) ℂ)
      (R' : Matrix (gaugeRepeatState I H A r s) (EndIndex s d) ℂ)
      (L' : Matrix (EndIndex s d) (gaugeRepeatState I H A r s) ℂ),
      (∀ (i : Fin s) (w w' : Fin s → Fin 2), w i = w' i →
        U w i.val = U w' i.val ∧ D w i.val = D w' i.val) →
      (∀ w (i : Fin s), (D w i.val).rank ≤ ρ) →
      φ (chainOutput (fun w j => Matrix.kronecker (1 : Matrix (Fin r × I) (Fin r × I) ℂ)
        (U w j) + D w j) R' L') ≤ exp (base * log 2 / a)),
    φ (chainOutput (fun w i => (mainBlock k w i).map z +
      (rowFactor k w i).map z * (colFactor k w i).map z) ((rightEnd k).map z) ((leftEnd k).map z))
      ≤ exp (base * log 2 / a) := by
  intro σ State
  let blocks := fun k j b h => entryMatrix (fun a => c a k j b h) (fun a => hc a k j b h)
  let rows := fun k j b => entryMatrix (fun a => P a k j b) (fun a => hp a k j b)
  let cols := fun k j b => entryMatrix (fun a => Q a k j b) (fun a => hq a k j b)
  let rightEnd := fun k => entryMatrix (fun a => R a k) (fun a => hright a k)
  let leftEnd := fun k => entryMatrix (fun a => L a k) (fun a => hleft a k)
  refine ⟨fun k w i => maskedBlocks I (.inl false) (blocks k i (chainLetter w i)),
    fun k w i => rows k i (chainLetter w i), fun k w i => cols k i (chainLetter w i),
    rightEnd, leftEnd, ?_, ?_⟩
  · intro a
    refine ⟨entryAssignment a, entryAssignment_fixed a, fun i => (entryAssignment_bound a hB i).1,
      fun i => (entryAssignment_bound a hB i).2, ?_⟩
    intro k w
    have hz : entryAssignment (digits := digits) (B := B) a (.inl false) = 0 := rfl
    have e : (fun i => (maskedBlocks I (.inl false) (blocks k i (chainLetter w i))).map (entryAssignment a) +
        (rows k i (chainLetter w i)).map (entryAssignment a) *
        (cols k i (chainLetter w i)).map (entryAssignment a)) =
        (fun i => assignedBlocks (repeatedInput I (c a k i (chainLetter w i))) +
          P a k i (chainLetter w i) * Q a k i (chainLetter w i)) := by
      funext i
      rw [maskedBlocks_map I _ _ _ hz]
      rfl
    rw [e]
    rfl
  · intro k z hz hr a base ha hb φ hn χ ψ mult mono add nonneg scalar bound
    exact localMaskTransport z hr a base ha hb φ hn χ ψ mult mono add nonneg scalar
      (.inl false) (hz (.inl false) false rfl) (blocks k) (rows k) (cols k)
      (rightEnd k) (leftEnd k) bound

end
end Q484.Criterion
