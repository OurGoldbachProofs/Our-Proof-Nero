import Q484.Smooth.OrbitEquiv
import Q484.Smooth.SpectatorLift

namespace Q484.Tensor
open Q484.Compression Q484.Smooth
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {σ Λ W X : Type} [Fintype σ] [DecidableEq σ] [Fintype Λ]
    [Fintype W] [Fintype X] {b m N n H J k : ℕ} (full : Finset σ)

/-- A full register uses the subgroup labels in an arbitrary enumeration. -/
theorem actualLabelIndex [NeZero N] (S : AddSubgroup (Fin b → ZMod N)) [Fintype S]
    (e : Λ ≃ S) (hs : S.index = m) : m * Fintype.card Λ = N ^ b := by
  rw [Fintype.card_congr e, ← Nat.card_eq_fintype_card, ← hs, S.index_mul_card,
    Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- The full selections contribute exactly the number of columns of the cube. -/
theorem actualLabelCard (hs : m * Fintype.card Λ = N ^ b) (hn : n = b * full.card) :
    Fintype.card (↥full → Fin m × Λ) = N ^ n := by
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin,
    hs, hn, pow_mul]

theorem actualLabelBound (hs : m * Fintype.card Λ = N ^ b) (hn : n = b * full.card)
    (U : ℕ) :
    (Fintype.card (↥full → Fin m × Λ) : ℝ) ≤ (N : ℝ)^n * (1 + 1/(U:ℝ)^300) := by
  rw [actualLabelCard full hs hn, Nat.cast_pow]
  exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))

theorem actualLabelLoss (hs : m * Fintype.card Λ = N ^ b) (hn : n = b * full.card) :
    Fintype.card (↥full → Fin m × Λ) - Fintype.card (Fin n → Fin N) = 0 := by
  rw [actualLabelCard full hs hn, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Nat.sub_self]

theorem actualStateCard
    (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J)) ≃ Fin H)
    (e₁ : X ≃ Fin H × (↥full → Fin m × Λ)) :
    Fintype.card X =
      Fintype.card (((RetainedBox full m J × (↥full → Λ)) × W) × (Fin k → Fin N)) :=
  Fintype.card_congr (e₁.trans
    (passiveEquiv (spectatorEquiv (orbitEquiv full m J Λ) W) idx).symm)

end Q484.Tensor
