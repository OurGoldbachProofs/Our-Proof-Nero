import Q484.Criterion.MaskedChain
import Q484.Criterion.SlicePosition

namespace Q484.Criterion
open Q484.Spectral Q484.Tensor Q484.Smooth Real

set_option maxHeartbeats 1500000 in
theorem physicalChain {T I H σ Systems α : Type} [Fintype I] [DecidableEq I] [Fintype H]
    {h m N s t : ℕ} (D : T → (Fin (m*s) → Fin 2) → ℕ → Matrix I I σ)
    (P : T → (Fin (m*s) → Fin 2) → ℕ → Matrix I H σ)
    (Q : T → (Fin (m*s) → Fin 2) → ℕ → Matrix H I σ)
    (R : T → Matrix I (EndIndex (m*s) (Fintype.card (sliceData h m N s))) σ)
    (L : T → Matrix (EndIndex (m*s) (Fintype.card (sliceData h m N s))) I σ)
    (mask : σ → Option Bool) (i₀ i₁ : σ)
    (h₀ : mask i₀ = some false) (h₁ : mask i₁ = some true)
    (φ : Systems → ((∀ i, siteBasis (m*s) (Fintype.card (sliceData h m N s)) t i) → ℂ) → ℝ)
    (base diam : ℝ) (digits : ℕ) (entryBound : ℝ)
    (good : α → Prop) (model : α → T → SliceSlot h m N s → ℂ)
    (factors : ∀ a, good a → ∃ z : σ → ℂ,
      (∀ i b, mask i = some b → z i = if b then 1 else 0) ∧
      (∀ i, ‖z i‖ + 2 / (2 : ℝ)^digits ≤ entryBound) ∧ (∀ i, ‖z i‖ ≤ 2^digits) ∧
      ∀ k j, ((L k).map z * gaugeProduct (fun i =>
        (D k (sliceWord h m N s j) i).map z + (P k (sliceWord h m N s j) i).map z *
        (Q k (sliceWord h m N s j) i).map z) (m*s) * (R k).map z)
        (sliceOutput h m N s j) (sliceInput h m N s j) = model a k j)
    (upper : ∀ b k (z : σ → ℂ), (∀ i c, mask i = some c → z i = if c then 1 else 0) →
      φ b (chainOutput (fun w i => (D k w i).map z + (P k w i).map z * (Q k w i).map z)
        ((R k).map z) ((L k).map z)) ≤ exp (base * log 2 / diam)) :
    let J := SliceSlot h m N s
    let Paths := StationPath (m*s) I (I ⊕ H)
    let position := slicePosition h m N s t
    let d := Fintype.card (sliceData h m N s)
    ∃ left right : T → J → Paths → σ,
    ∃ first second : T → J → Paths → Fin (m*s) → σ,
    (∀ a, good a → ∃ z : σ → ℂ,
      (∀ i b, mask i = some b → z i = if b then 1 else 0) ∧
      (∀ i, ‖z i‖ + 2 / (2 : ℝ)^digits ≤ entryBound) ∧ (∀ i, ‖z i‖ ≤ 2^digits) ∧
      ∀ k j, (∑ i, z (left k j i) * z (right k j i) *
        ∏ u, z (first k j i u) * z (second k j i u)) = model a k j) ∧
    ∀ b k (f : MvPolynomial (T ⊕ σ) ℤ →+* ℂ),
      (∀ i c, mask i = some c → f (MvPolynomial.X (Sum.inr i)) = if c then 1 else 0) →
      ∃ M : (Fin (m*s) → Fin 2) → ℕ → Matrix I I ℂ,
      ∃ R' : Matrix I (EndIndex (m*s) d) ℂ, ∃ L' : Matrix (EndIndex (m*s) d) I ℂ,
      (∀ u i, f (pathEntry left right first second k (position ((groupLegs (m*s) d t).symm u) i)) =
        (L' * gaugeProduct (M (fun j => u (.inr j) i)) (m*s) * R')
          (u (.inl 1) i) (u (.inl 0) i)) ∧
      φ b (chainOutput M R' L') ≤ exp (base * log 2 / diam) := by
  intro J Paths position d
  let x := sliceInput h m N s
  let y := sliceOutput h m N s
  let w := sliceWord h m N s
  refine ⟨fun k j p => L k (y j) (p.1 0), fun k j p => R k (p.1 (Fin.last _)) (x j),
    fun k j p i => maskLeft (D k (w j) i.rev.val) (P k (w j) i.rev.val) (p.1 i.castSucc) (p.2 i),
    fun k j p i => maskRight (Q k (w j) i.rev.val) i₀ i₁ (p.2 i) (p.1 i.succ),
    ?_, maskedChain D P Q R L x y w position (slicePosition_group h m N s t)
      mask i₀ i₁ h₀ h₁ φ base diam upper⟩
  intro a ha
  obtain ⟨z,hz,hb,hr,he⟩ := factors a ha
  refine ⟨z,hz,hb,hr,?_⟩
  intro k j
  exact (maskedPathSum (fun k j => D k (w j)) (fun k j => P k (w j))
    (fun k j => Q k (w j)) R L x y k j (m*s) mask i₀ i₁ h₀ h₁ z hz).trans (he k j)

end Q484.Criterion
