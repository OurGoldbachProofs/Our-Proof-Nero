import Q484.Spectral.PlanarInput
import Q484.Spectral.WiresOfDiagonal

namespace Q484.Spectral
open scoped Classical

/-- Quantified input to the whole construction.  The same collection of
systems serves every placement and every choice of the two errors. -/
noncomputable def PlanarInput.ofATG {Γ : Type*} [Nonempty Γ]
    (Δ : Set (ℝ × ℝ) → ℝ)
    (hull : ∀ A B, convexHull ℝ A = convexHull ℝ B → Δ A = Δ B)
    (pair : ∀ p q, Δ {p,q} = (cartesianLength p q + cartesianLength q p) / 2)
    (triple : ∀ p q r, Δ {p,q,r} =
      (cartesianLength p q + cartesianLength r p + cartesianLength q r) / 2)
    (lower : ∀ p q r v, cartesianLength q r ≤ Δ {p,q,r,v})
    (tree : ∀ p q r v, Δ {p,q,r,v} ≤
      cartesianLength p q + cartesianLength q r + cartesianLength r v)
    (system : Γ → WholePlane Δ)
    (shared : ∀ γ, (system γ).diagonals)
    (support : ∀ γ, (system γ).supportLaw)
    (comparison : fullComparison system) : PlanarInput Γ where
  Δ := Δ
  hull := hull
  pair := pair
  triple := triple
  lower := lower
  tree := tree
  system := system
  shared := shared
  binary := fun γ => (system γ).allWires_of_diagonals (shared γ) pair
  support := support
  comparison := comparison

end Q484.Spectral
