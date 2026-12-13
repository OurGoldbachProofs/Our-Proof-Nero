import HistoryHigh
import HistoryPadding
import InitialDanger

namespace E949.History
open E949.Ranked E949.Restriction.Padding
noncomputable section
open scoped Classical

variable {α σ : Type} [LinearOrder α] [OrderBot α]
    (X : Frame α) (src : X.coord → σ) (side : σ → Option Bool)
    (ξ : σ) (x y : σ → ℚ)

def SplitAt (w : X.coord → ℚ) (i k : X.coord) : Prop :=
  i ≠ k ∧ src i = src k ∧ side (src i) = some true ∧ w i ≠ 0 ∧ w k ≠ 0

def Unsplit (w : X.coord → ℚ) : Prop := ∀ i k, ¬ SplitAt X src side w i k

def Hit (p w : X.coord → ℚ) (j : X.coord) : Prop :=
  p j ≠ 0 ∧ w j = p j ∧ ∀ i k, i ≠ k → w i ≠ p i → w k ≠ p k → j ∉ X.closure i k

/-- Geometric properties of a mixed positive point. The coefficient in an
unsplit fibre is twice the half-amplitude used below. -/
structure Shape (w : X.coord → ℚ) : Prop where
  top : ∃ k, side (src k) = some true ∧ w k ≠ 0 ∧ height X.ht w ≤ X.ht k
  axis : ∃ i, src i = ξ ∧ side (src i) = some false ∧ w i ≠ 0 ∧
    ∀ k, side (src k) = some true → w k ≠ 0 → height X.ht w ≤ rank X.ht X.pair {i,k}
  cover : ∀ j, side (src j) = none → w j ≠ 0 →
    ∃ i k, side (src i) = some false ∧ side (src k) = some true ∧
      w i ≠ 0 ∧ w k ≠ 0 ∧ j ∈ X.closure i k
  amplitude : ∃ a : ℚ, a ≠ 0 ∧
    (∀ i, side (src i) = some true → w i ≠ 0 →
      w i = 2*a*y (src i) ∨ (w i = a*y (src i) ∧
        ∃ k, SplitAt X src side w i k ∧ height X.ht w ≤ rank X.ht X.pair {i,k})) ∧
    (Unsplit X src side w → ∃ b : ℚ, 0 < b*a ∧
      ∀ i, side (src i) = some false → w i ≠ 0 → w i = b*x (src i))

/-- A mixed dangerous centre belongs to one initial copy. -/
structure Centre (p : X.coord → ℚ) (j : X.coord) : Prop where
  right : side (src j) = some true
  unique : Unsplit X src side p
  axis : ∃ i, src i = ξ ∧ side (src i) = some false ∧ p i ≠ 0 ∧
    height X.ht p ≤ rank X.ht X.pair {i,j}
  scale : ∃ a : ℚ, a ≠ 0 ∧ ∀ k, side (src k) = some true → p k ≠ 0 → p k = a*y (src k)

/-- The pure graph excludes split pairs, and fork uniqueness controls
their signs and all shared unsplit coordinates. -/
structure ForkControl (p : X.coord → ℚ) : Prop where
  purePoint : ∀ w ∈ X.spectrum, Mixed (side ∘ src) w → ∀ i k,
    SplitAt X src side w i k → ∀ z ∈ X.spectrum, ¬ Mixed (side ∘ src) z → z i = 0 ∨ z k = 0
  pureCentre : ∀ w ∈ X.spectrum, Mixed (side ∘ src) w → ∀ i k,
    SplitAt X src side w i k → p i = 0 ∨ p k = 0
  shared : ∀ w ∈ X.spectrum, Mixed (side ∘ src) w →
    ∀ z ∈ X.spectrum, Mixed (side ∘ src) z → ∀ i k,
    SplitAt X src side w i k → SplitAt X src side z i k →
    w i = z i ∨ ∀ j, side (src j) ≠ some true → w j ≠ 0 → z j ≠ 0 → w j = -z j

end
end E949.History

