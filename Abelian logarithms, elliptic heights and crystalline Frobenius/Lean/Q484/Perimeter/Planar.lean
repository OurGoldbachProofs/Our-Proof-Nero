import Q484.Perimeter.Theorem
import Q484.Perimeter.Gluing

namespace Q484.Perimeter
open Q484.Spectral

/-- Once the two-reader test has identified the plane price, projection
widths give the copying inequality with an arbitrary nonempty reader set. -/
theorem diagonal_copy_from_diagonals {Δ : Set (ℝ × ℝ) → ℝ}
    (G : WholePlane Δ) (diag : G.diagonals)
    (pos : ∀ t : Set (ℝ × ℝ), t.Finite → t.Nontrivial → 0 < Δ t)
    (pair : ∀ a b, Δ {a,b} = cartesianLength a b) :
    ExternalDiagonalCopy Δ := by
  intro I V hi ni hv h z _
  have flat := perimeter_from_diagonals G diag pos pair
  rw [flat (insert z V) (hv.insert z) (Set.insert_nonempty _ _),
    flat V hv (ni.mono h), flat (insert z I) (hi.insert z) (Set.insert_nonempty _ _),
    flat I hi ni]
  linarith only [perimeter_increment hi ni hv h z]

/-- For systems given on the finite-hull extension, any single member
determines the common scale. The system family, its support law and
comparison are those of the ambient spectral theorem. -/
noncomputable def planar_from_diagonals {Γ : Type*} [Nonempty Γ]
    (price : Set (ℝ × ℝ) → ℝ)
    (system : Γ → WholePlane (finiteHullExtension price))
    (shared : ∀ γ, (system γ).diagonals)
    (pos : ∀ t : Set (ℝ × ℝ), t.Finite → t.Nontrivial → 0 < finiteHullExtension price t)
    (pair : ∀ a b, finiteHullExtension price {a,b} = cartesianLength a b)
    (support : ∀ γ, (system γ).supportLaw)
    (comparison : fullComparison system) : PlanarInput Γ := by
  let γ := Classical.arbitrary Γ
  have h := perimeter_from_diagonals (system γ) (shared γ) pos pair
  refine PlanarInput.ofATG (finiteHullExtension price) ?_ ?_ ?_ ?_ ?_
    system shared support comparison
  · intro s t e
    unfold finiteHullExtension
    rw [e]
  · intro p q
    rw [h {p,q} (by simp) (by simp), Q484.Tensor.δ_pair]
  · intro p q r
    rw [h {p,q,r} (by simp) (by simp), Q484.Tensor.δ_triple]
  · intro p q r v
    rw [h {p,q,r,v} (by simp) (by simp)]
    exact Q484.Tensor.δ_lower p q r v
  · intro p q r v
    rw [h {p,q,r,v} (by simp) (by simp)]
    exact Q484.Tensor.δ_tree p q r v

end Q484.Perimeter

#print axioms Q484.Perimeter.perimeter_from_diagonals
#print axioms Q484.Perimeter.diagonal_copy_from_diagonals
#print axioms Q484.Perimeter.planar_from_diagonals
