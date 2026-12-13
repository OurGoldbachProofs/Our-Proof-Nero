import MarkerAPI
namespace E949.History
open E949.Ranked E949.Restriction.Padding
noncomputable section
open scoped Classical
variable {α σ : Type} [LinearOrder α] [OrderBot α]
    {X : Frame α} {src : X.coord → σ} {side : σ → Option Bool}
    {ξ : σ} {x y : σ → ℚ} {p w z : X.coord → ℚ} {j : X.coord}


structure PairProfile (X : Frame α) (src : X.coord → σ) (side : σ → Option Bool)
    (ξ : σ) (y : σ → ℚ) (p : X.coord → ℚ) (j : X.coord) : Prop where
  centre : Centre X src side ξ y p j
  mixed : Mixed (side ∘ src) p
  complete : ∀ s, side s = some true → y s ≠ 0 → ∃ k, src k = s ∧ p k ≠ 0
  cover : ∀ a, side (src a) = none → p a ≠ 0 →
    ∃ i k, side (src i) = some false ∧ side (src k) = some true ∧
      p i ≠ 0 ∧ p k ≠ 0 ∧ a ∈ X.closure i k

def MixedPSafe (X : Frame α) (src : X.coord → σ) (side : σ → Option Bool)
    (ξ : σ) (y : σ → ℚ) : Prop :=
  ∀ (p : X.coord → ℚ) (j : X.coord) U, Danger X p j U → PairProfile X src side ξ y p j →
    p ∉ X.spectrum → p j ≠ 0 →
    ∀ w ∈ X.spectrum, ∀ z ∈ X.spectrum, w+z=p+p → w j=p j → z j=p j → False

end
end E949.History


