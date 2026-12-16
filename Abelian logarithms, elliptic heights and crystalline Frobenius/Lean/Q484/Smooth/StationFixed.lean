import Q484.Smooth.LabelFixed
import Q484.Smooth.PassiveTransport
import Q484.Smooth.SpectatorAction
import Q484.Smooth.SpectatorLift
namespace Q484.Smooth
open Q484.Compression
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3900000 in
theorem stationFixed {H n N s k m J : ℕ} [NeZero N] {σ Λ F K I : Type*} [Fintype I] [DecidableEq I] (W : Type*) [Fintype W] [DecidableEq W]
    [Fintype σ] [DecidableEq σ] [Fintype Λ] [DecidableEq Λ]
    [Fintype F] [DecidableEq F] [Field K]
    (full : Finset σ) (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J)) ≃ Fin H)
    (e : I ≃ Fin H × (↥full → Fin m × Λ))
    (a : ↥full → Λ → (Fin n → ℤ) →+ ℂ) (b : ↥full → (Fin n → ℤ) →+ ℂ)
    (f : (Fin n → Fin N) ↪ F)
    (A : Matrix (↥full → Fin m × Λ) F ℂ) (D : Matrix F (↥full → Fin m × Λ) ℂ)
    (hda : D * A = 1)
    (hA : ∀ y i, A y (f i) = ∏ r, fullColumn m (a r) (b r) (fun j => (i j).val) (y r))
    (t : Fin (n*s) × Bool) (u : ℤ) (d : Fin k → ℤ) (hd : ∀ j i, (digitFactor m (d j) j i).natAbs ≤ m) (heq : u = ∑ j, ∏ i, digitFactor m (d j) j i)
    (S : Finset (Finset (Fin k))) (h : Finset.univ ∈ S)
    (q : ↥S → W → ((↥full → Λ) → ℂ × (σ → ℂ)))
    (hq : q ⟨Finset.univ,h⟩ = fun _ : W => labelDirection full a b (Pi.single (gridActive t) 1))
    (U V : Matrix (Fin H) (Fin H) ℂ) (huv : U * V = 1) (hvu : V * U = 1)
    (τ : K →+* ℂ) (B δ : ℝ) (hB : 1 ≤ B) (hδ : 0 ≤ δ) :
    let X := (RetainedBox full m J × (↥full → Λ)) × W

    let e₀ := passiveEquiv (spectatorEquiv (orbitEquiv full m J Λ) W) idx
    let C := passiveTransport e e₀ U
    let R := passiveTransport e₀ e V
    let P := fun l => C * selectionAlphabet N S q (spectatorAction W (labelAction full m J)) l * R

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
  intro X e₀ C R
  obtain ⟨hc,hr,hcr⟩ := passiveTransport_spec e e₀ U V huv hvu
  refine orbitFixed e f A D hda (prodOrbit m a b) (prodOrbit_add m a b)
    (-(AddMonoidHom.id (Fin n → ℤ))) (fun i => ∏ r, fullColumn m (a r) (b r) 0 (i r))
    (fun y i => (hA y i).trans (productColumn full m a b _ y).symm)
    t u d hd heq S h q (spectatorAction W (labelAction full m J)) (spectatorAction_zero W _ (labelAction_zero full m J))
    (spectatorAction_add W _ (labelAction_add full m J)) C R hc hr ?_ τ B δ hB hδ
  rw [hq, spectatorDigit, labelDirection_single, labelOrbit, spectatorLift, passiveLift _ idx]
  simp only [AddMonoidHom.neg_apply, AddMonoidHom.id_apply, neg_neg]
  exact hcr _

end Q484.Smooth








