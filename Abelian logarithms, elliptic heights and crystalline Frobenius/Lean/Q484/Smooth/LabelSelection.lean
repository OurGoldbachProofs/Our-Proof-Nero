import Q484.Smooth.OrbitSelection
import Q484.Smooth.PassiveOrbit
import Q484.Smooth.PassiveChange

namespace Q484.Smooth
open Q484.Compression

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3900000 in
theorem labelSelection {H n N s k m J : ℕ} [NeZero N] {σ Λ F K : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype Λ] [DecidableEq Λ]
    [Fintype F] [DecidableEq F] [Field K]
    (full : Finset σ) (idx : ((Fin k → Fin N) × JetIndex (fullᶜ).card J) ≃ Fin H)
    (a : ↥full → Λ → (Fin n → ℤ) →+ ℂ) (b : ↥full → (Fin n → ℤ) →+ ℂ)
    (f : (Fin n → Fin N) ↪ F)
    (A : Matrix (↥full → Fin m × Λ) F ℂ) (D : Matrix F (↥full → Fin m × Λ) ℂ)
    (hda : D * A = 1)
    (hA : ∀ y i, A y (f i) = ∏ r, fullColumn m (a r) (b r) (fun j => (i j).val) (y r))
    (t : Fin (n*s) × Bool) (u : ℤ) (hm : 0 < m) (hu : u.natAbs < m^k)
    (S : Finset (Finset (Fin k))) (h : Finset.univ ∈ S)
    (q : ↥S → ((↥full → Λ) → ℂ × (σ → ℂ)))
    (hq : q ⟨Finset.univ,h⟩ = labelDirection full a b (Pi.single (gridActive t) 1))
    (U V : Matrix (Fin H) (Fin H) ℂ) (huv : U * V = 1) (hvu : V * U = 1)
    (τ : K →+* ℂ) (B δ : ℝ) (hB : 1 ≤ B) (hδ : 0 ≤ δ) :
    let X := RetainedBox full m J × (↥full → Λ)
    let I := X × (Fin k → Fin N)
    let e := passiveEquiv (orbitEquiv full m J Λ) idx
    let C := passiveChange e U
    let R := passiveChange e V
    let P := fun l => C * selectionAlphabet N S q (labelAction full m J) l * R
    ∃ d : Fin k → ℤ, (∀ j i, (digitFactor m (d j) j i).natAbs ≤ m) ∧
    ∀ (Z : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix I I K)
      (L ε : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix I I ℂ),
      (∀ l, (Z l).map τ = P l + L l + ε l) →
      (∀ l i j, ‖P l i j‖ ≤ B) →
      (∀ l i j, ‖P l i j + ε l i j‖ ≤ B) →
      (∀ l i j, ‖ε l i j‖ ≤ δ) →
      ∃ M : Matrix I I ℂ,
        (distinguishedLift e (fullWaveTerm f A D t u) - M).rank * N ≤
          H * (Fintype.card (Fin n → Fin N) * u.natAbs +
            (Fintype.card (↥full → Fin m × Λ) - Fintype.card (Fin n → Fin N)) * N) +
          k * (Fintype.card (X × (Fin k → Fin N)) * (2^k * (k*m))) +
            ((digitLetters m d).map fun l => (L l).rank).sum * N ∧
        ∀ i j, ‖M i j - τ (((digitLetters m d).map Z).prod i j)‖ ≤
          (Fintype.card I : ℝ)^(k * (3 * 2^k)) * (k * (3 * 2^k) + 1 : ℕ) *
            B^(k * (3 * 2^k)) * δ := by
  intro X I e C R
  obtain ⟨hc,hr,hcr⟩ := passiveChange_spec e U V huv hvu
  refine orbitSelection e f A D hda (prodOrbit m a b) (prodOrbit_add m a b)
    (-(AddMonoidHom.id (Fin n → ℤ))) (fun i => ∏ r, fullColumn m (a r) (b r) 0 (i r))
    (fun y i => (hA y i).trans (productColumn full m a b _ y).symm)
    t u hm hu S h q (labelAction full m J) (labelAction_zero full m J)
    (labelAction_add full m J) C R hc hr ?_ τ B δ hB hδ
  rw [hq, passiveOrbit full m J a b _ u idx]
  simp only [AddMonoidHom.neg_apply, AddMonoidHom.id_apply, neg_neg]
  exact hcr _

end Q484.Smooth
