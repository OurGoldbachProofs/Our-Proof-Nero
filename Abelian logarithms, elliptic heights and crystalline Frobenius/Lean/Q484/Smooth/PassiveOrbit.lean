import Q484.Smooth.LabelOrbit
import Q484.Smooth.PassiveLift
import Q484.Smooth.MixedDigit

namespace Q484.Smooth
open Q484.Compression

variable {σ Λ : Type*} [Fintype σ] [DecidableEq σ] [Fintype Λ] [DecidableEq Λ]
  (full : Finset σ) (m J : ℕ) {n H N k : ℕ}

set_option maxHeartbeats 1200000 in
theorem passiveOrbit (a : ↥full → Λ → (Fin n → ℤ) →+ ℂ)
    (b : ↥full → (Fin n → ℤ) →+ ℂ) (i : Fin n) (u : ℤ)
    (f : ((Fin k → Fin N) × JetIndex (fullᶜ).card J) ≃ Fin H) :
    digitAction N k (labelDirection full a b (Pi.single i 1)) (labelAction full m J) u =
      distinguishedLift (passiveEquiv (orbitEquiv full m J Λ) f)
        (prodOrbit m a b (Pi.single i u)) := by
  unfold digitAction
  rw [labelDirection_single, labelOrbit, passiveLift _ f]

theorem productColumn (a : ↥full → Λ → (Fin n → ℤ) →+ ℂ)
    (b : ↥full → (Fin n → ℤ) →+ ℂ) (x : Fin n → ℤ) (i : ↥full → Fin m × Λ) :
    (prodOrbit m a b (-x)).mulVec (fun j =>
      ∏ r, fullColumn m (a r) (b r) 0 (j r)) i =
      ∏ r, fullColumn m (a r) (b r) x (i r) := by
  rw [prodOrbit_column, zero_sub, neg_neg]

end Q484.Smooth
