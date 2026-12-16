import Q484.Tensor.OrbitSelection
import Q484.Smooth.LabelFixed

namespace Q484.Tensor
open Q484.Smooth Q484.Compression

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000 in
theorem labelOrbitSelection {H n N s k m J : ℕ} [NeZero N] {σ Λ F K : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype Λ] [DecidableEq Λ]
    [Fintype F] [DecidableEq F] [Field K] [NumberField K]
    (full : Finset σ) (idx : ((Fin k → Fin N) × JetIndex (fullᶜ).card J) ≃ Fin H)
    (a : ↥full → Λ → (Fin n → ℤ) →+ ℂ) (b : ↥full → (Fin n → ℤ) →+ ℂ)
    (f : (Fin n → Fin N) ↪ F)
    (A : Matrix (↥full → Fin m × Λ) F ℂ) (D : Matrix F (↥full → Fin m × Λ) ℂ)
    (hda : D * A = 1)
    (hA : ∀ y i, A y (f i) = ∏ r, fullColumn m (a r) (b r) (fun j => (i j).val) (y r))
    (t : Fin (n*s) × Bool) (u : ℤ) (d : Fin k → ℤ) (hd : ∀ j i, (digitFactor m (d j) j i).natAbs ≤ m) (heq : u = ∑ j, ∏ i, digitFactor m (d j) j i)
    (S : Finset (Finset (Fin k))) (h : Finset.univ ∈ S)
    (q : ↥S → ((↥full → Λ) → ℂ × (σ → ℂ)))
    (hq : q ⟨Finset.univ,h⟩ = labelDirection full a b (Pi.single (gridActive t) 1))
    (U V : Matrix (Fin H) (Fin H) ℂ) (huv : U * V = 1) (hvu : V * U = 1)
    (τ : K →+* ℂ) (B δ : ℝ) (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (J₀ : Ideal (NumberField.RingOfIntegers K)) (B₀ η : ℝ) (ρ : ℕ) (hb : 0 ≤ B₀) :
    let X := RetainedBox full m J × (↥full → Λ)
    let I := X × (Fin k → Fin N)
    let e := passiveEquiv (orbitEquiv full m J Λ) idx
    let C := passiveChange e U
    let R := passiveChange e V
    let P := fun l => C * selectionAlphabet N S q (labelAction full m J) l * R

    ∀ (Z : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix I I K)
      (L ε : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix I I ℂ),
      (∀ l, boundedLetter m l → (Z l).map τ = P l + L l + ε l) →
      (∀ l, boundedLetter m l → ∀ i j, ‖P l i j‖ ≤ B) →
      (∀ l, boundedLetter m l → ∀ i j, ‖P l i j + ε l i j‖ ≤ B) →
      (∀ l, boundedLetter m l → ∀ i j, ‖ε l i j‖ ≤ δ) →
      (∀ l, boundedLetter m l → ∀ i j, IdealClears J₀ (Z l i j)) →
      (∀ l, boundedLetter m l → ∀ (v : K →+* ℂ) i j, ‖v (Z l i j)‖ ≤ B₀) →
      H * (Fintype.card (Fin n → Fin N) * u.natAbs +
        (Fintype.card (↥full → Fin m × Λ) - Fintype.card (Fin n → Fin N)) * N) +
        k * (Fintype.card (X × (Fin k → Fin N)) * (2^k * (k*m))) +
        ((digitLetters m d).map fun l => (L l).rank).sum * N ≤ ρ * N →
      (Fintype.card I : ℝ)^(k * (3 * 2^k)) * (k * (3 * 2^k) + 1 : ℕ) *
        B^(k * (3 * 2^k)) * δ ≤ η →
      let letter := ((digitLetters m d).map Z).prod
      (∀ i j, IdealClears (J₀ ^ (k * (3 * 2^k))) (letter i j)) ∧
      (∀ (v : K →+* ℂ) i j, ‖v (letter i j)‖ ≤
        ((Fintype.card I : ℝ) * B₀ + 1)^(k * (3 * 2^k))) ∧
      ∃ M : Matrix I I ℂ, (distinguishedLift e (fullWaveTerm f A D t u) - M).rank ≤ ρ ∧
        ∀ i j, ‖M i j - τ (letter i j)‖ ≤ η := by
  intro X I e C R P Z L ε hz ha hp herr hden hsize hr he
  exact digitSelectionBounds d hd Z τ (distinguishedLift e (fullWaveTerm f A D t u))
    J₀ B₀ _ η _ ρ hden hb hsize hr he
    (labelFixed full idx a b f A D hda hA t u d hd heq S h q hq U V huv hvu τ B δ hB hδ
      Z L ε hz ha hp herr)

end Q484.Tensor





