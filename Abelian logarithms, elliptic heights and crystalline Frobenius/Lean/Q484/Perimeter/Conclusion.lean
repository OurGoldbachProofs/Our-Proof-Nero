import Q484.Perimeter.Normalize
import Q484.Perimeter.Transport

namespace Q484.Perimeter
open Q484.Spectral

variable {Δ : Set (ℝ × ℝ) → ℝ}

/-- Finite powers suffice in every characteristic-zero field. The binary
law on a subset is stated in the ambient system, so no extension of
scalars or compatible choice of complex extensions is used. -/
theorem perimeter_of_bits {𝕜 : Type} [Field 𝕜] [CharZero 𝕜]
    (G : Scalar.WholePlane 𝕜 Δ) (bits : G.bits)
    (pos : ∀ t : Set (ℝ × ℝ), t.Finite → t.Nontrivial → 0 < Δ t)
    (pair : ∀ a b, Δ {a,b} = cartesianLength a b) : ExternalFlatPrice Δ :=
  Scalar.perimeter_from_diagonals G (G.diagonals_of_bits bits) pos pair

theorem rational_perimeter_of_bits (G : Scalar.WholePlane ℚ Δ) (bits : G.bits)
    (pos : ∀ t : Set (ℝ × ℝ), t.Finite → t.Nontrivial → 0 < Δ t)
    (pair : ∀ a b, Δ {a,b} = cartesianLength a b) : ExternalFlatPrice Δ :=
  perimeter_of_bits G bits pos pair

theorem perimeter_of_normalized (G : WholePlane Δ) (norm : normalized G)
    (support : G.supportLaw)
    (pos : ∀ t : Set (ℝ × ℝ), t.Finite → t.Nontrivial → 0 < Δ t)
    (pair : ∀ a b, Δ {a,b} = cartesianLength a b) : ExternalFlatPrice Δ :=
  perimeter_of_bits (Scalar.ofComplexPlane G) (bits_of_normalized G norm support pos pair) pos pair

noncomputable def planar_of_normalized {Γ : Type*} [Nonempty Γ]
    (G : Γ → WholePlane Δ) (norm : ∀ γ, normalized (G γ))
    (empty : Δ ∅ = 0)
    (pos : ∀ t : Set (ℝ × ℝ), t.Finite → t.Nontrivial → 0 < Δ t)
    (pair : ∀ a b, Δ {a,b} = cartesianLength a b)
    (support : ∀ γ, (G γ).supportLaw)
    (comparison : fullComparison G) : PlanarInput Γ :=
  planar_from_original G (fun γ => shared_of_normalized _ (norm γ) (support γ) pos pair)
    empty pos pair support comparison

end Q484.Perimeter

#print axioms Q484.Perimeter.perimeter_of_bits
#print axioms Q484.Perimeter.rational_perimeter_of_bits
#print axioms Q484.Perimeter.perimeter_of_normalized
#print axioms Q484.Perimeter.planar_of_normalized
