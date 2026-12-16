import Q484.Smooth.GridStationFixed
import Q484.Smooth.LetterWitness
namespace Q484.Smooth
open Q484.Compression Q484.Readout
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3900000 in
theorem gridWitness {H n N s k m J : ℕ} [NeZero N] {σ Λ F K I κ : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] (W : Type) [Fintype W] [DecidableEq W]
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
    (τ : K →+* ℂ) (r : ℕ) (B δ : ℝ) (hB : 1 ≤ B) (hδ : 0 ≤ δ) :
    let X := (RetainedBox full m J × (↥full → Λ)) × W

    let e₀ := passiveEquiv (spectatorEquiv (orbitEquiv full m J Λ) W) idx
    let C := passiveTransport e e₀ U
    let R := passiveTransport e₀ e V
    let q := coordinatePhase (gridCoefficient full key v H₀ rest) b (key (gridActive t))
    let P := fun l => C * selectionAlphabet N Finset.univ q (spectatorAction W (labelAction full m J)) l * R

    ∀ (Z : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix I I K),
      (∀ l, boundedLetter m l → ∀ i j, ‖P l i j‖ ≤ B) →
      (∀ l, boundedLetter m l → ∃ L E : Matrix I I ℂ,
        (Z l).map τ = P l + L + E ∧ L.rank ≤ r ∧ ∀ i j, ‖E i j‖ ≤ δ) →
      ∃ M : Matrix I I ℂ,
        (distinguishedLift e (fullWaveTerm f A D t u) - M).rank * N ≤
          H * (Fintype.card (Fin n → Fin N) * u.natAbs +
            (Fintype.card (↥full → Fin m × Λ) - Fintype.card (Fin n → Fin N)) * N) +
          k * (Fintype.card (X × (Fin k → Fin N)) * (2^k * (k*m))) +
            k * (3 * 2^k) * r * N ∧
        ∀ i j, ‖M i j - τ (((digitLetters m d).map Z).prod i j)‖ ≤
          (Fintype.card I : ℝ)^(k * (3 * 2^k)) * (k * (3 * 2^k) + 1 : ℕ) *
            (B + δ)^(k * (3 * 2^k)) * δ := by
  intro X e₀ C R q P Z hp hw
  obtain ⟨L,E,he,hE,hr⟩ := letterWitness τ P Z r δ hw
  obtain ⟨M,hm,hz⟩ := gridStationFixed W full idx e key v H₀ rest b f A D hda hA
    t u d hd heq U V huv hvu τ (B + δ) δ (hB.trans (le_add_of_nonneg_right hδ)) hδ
    Z L E he
    (fun l hl i j => (hp l hl i j).trans (le_add_of_nonneg_right hδ))
    (fun l hl i j => (norm_add_le _ _).trans (add_le_add (hp l hl i j) (hE l hl i j)))
    hE
  exact ⟨M,hm.trans (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right N (hr d))),hz⟩

end Q484.Smooth


