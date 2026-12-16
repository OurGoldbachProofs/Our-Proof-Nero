import Q484.Smooth.StationFixed
import Q484.Smooth.GridCoefficient
namespace Q484.Smooth
open Q484.Compression Q484.Readout
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3900000 in
theorem gridStationFixed {H n N s k m J : ℕ} [NeZero N] {σ Λ F K I κ : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] (W : Type) [Fintype W] [DecidableEq W]
    [Fintype σ] [DecidableEq σ] [Fintype Λ] [DecidableEq Λ]
    [Fintype F] [DecidableEq F] [Field K]
    (full : Finset σ) (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J)) ≃ Fin H)
    (e : I ≃ Fin H × (↥full → Fin m × Λ))
    (key : Fin n ↪ (Fin k → κ))
    (v : ↥full → Λ → Fin n → ZMod N) (H₀ : ↥full → Fin n → ℂ)
    (rest : W → (Fin k → κ) → (↥full → Λ) → ℂ × (σ → ℂ))
    (b : W → Fin k → κ → ℂ)
    (f : (Fin n → Fin N) ↪ F)
    (A : Matrix (↥full → Fin m × Λ) F ℂ) (D : Matrix F (↥full → Fin m × Λ) ℂ)
    (hda : D * A = 1)
    (hA : ∀ y i, A y (f i) = ∏ r : ↥full, Complex.exp (2 * Real.pi * Complex.I *
      (∑ p, ((i p).val : ZMod N) * v r (y r).2 p).val / N) *
      characterJet m (∑ p, ((i p).val : ℂ) * H₀ r p) (y r).1)
    (t : Fin (n*s) × Bool) (u : ℤ) (d : Fin k → ℤ) (hd : ∀ j i, (digitFactor m (d j) j i).natAbs ≤ m) (heq : u = ∑ j, ∏ i, digitFactor m (d j) j i)
    (U V : Matrix (Fin H) (Fin H) ℂ) (huv : U * V = 1) (hvu : V * U = 1)
    (τ : K →+* ℂ) (B δ : ℝ) (hB : 1 ≤ B) (hδ : 0 ≤ δ) :
    let X := (RetainedBox full m J × (↥full → Λ)) × W

    let e₀ := passiveEquiv (spectatorEquiv (orbitEquiv full m J Λ) W) idx
    let C := passiveTransport e e₀ U
    let R := passiveTransport e₀ e V
    let q := coordinatePhase (gridCoefficient full key v H₀ rest) b (key (gridActive t))
    let P := fun l => C * selectionAlphabet N Finset.univ q (spectatorAction W (labelAction full m J)) l * R

    ∀ (Z : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix I I K)
      (L ε : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix I I ℂ),
      (∀ l, boundedLetter m l → (Z l).map τ = P l + L l + ε l) →
      (∀ l, boundedLetter m l → ∀ i j, ‖P l i j‖ ≤ B) →
      (∀ l, boundedLetter m l → ∀ i j, ‖P l i j + ε l i j‖ ≤ B) →
      (∀ l, boundedLetter m l → ∀ i j, ‖ε l i j‖ ≤ δ) →
      ∃ M : Matrix I I ℂ,
        (distinguishedLift e (fullWaveTerm f A D t u) - M).rank * N ≤
          H * (Fintype.card (Fin n → Fin N) * u.natAbs +
            (Fintype.card (↥full → Fin m × Λ) - Fintype.card (Fin n → Fin N)) * N) +
          k * (Fintype.card (X × (Fin k → Fin N)) * (2^k * (k*m))) +
            ((digitLetters m d).map fun l => (L l).rank).sum * N ∧
        ∀ i j, ‖M i j - τ (((digitLetters m d).map Z).prod i j)‖ ≤
          (Fintype.card I : ℝ)^(k * (3 * 2^k)) * (k * (3 * 2^k) + 1 : ℕ) *
            B^(k * (3 * 2^k)) * δ := by
  exact stationFixed W full idx e (gridLabelA full v) (gridLabelB full H₀)
    f A D hda (fun y i => (hA y i).trans (grid_label_column full m v H₀ y i))
    t u d hd heq Finset.univ (Finset.mem_univ _)
    (coordinatePhase (gridCoefficient full key v H₀ rest) b (key (gridActive t)))
    (gridCoefficient_direction full key v H₀ rest b (gridActive t))
    U V huv hvu τ B δ hB hδ

end Q484.Smooth
