import Q484.Spectral.FullComparison
import Q484.Spectral.FullDiagonal
import Q484.Spectral.FullWire
import Q484.Spectral.RestrictedPlacement
import Q484.Spectral.StationBudget

namespace Q484.Spectral
open Q484.Upper Q484.Criterion Real
open scoped Classical
noncomputable section

/-- External input from Arithmetic tensor geometry, Theorem 1.1, and
the elementary half-perimeter properties.  Γ indexes the whole-plane
systems used in its comparison.  No chain, rank or approximation
parameters occur in this input. -/
structure PlanarInput (Γ : Type*) where
  [inhabitedSystems : Nonempty Γ]
  Δ : Set (ℝ × ℝ) → ℝ
  hull : ∀ A B, convexHull ℝ A = convexHull ℝ B → Δ A = Δ B
  pair : ∀ p q, Δ {p,q} = (cartesianLength p q + cartesianLength q p) / 2
  triple : ∀ p q r, Δ {p,q,r} =
    (cartesianLength p q + cartesianLength r p + cartesianLength q r) / 2
  lower : ∀ p q r v, cartesianLength q r ≤ Δ {p,q,r,v}
  tree : ∀ p q r v, Δ {p,q,r,v} ≤
    cartesianLength p q + cartesianLength q r + cartesianLength r v
  system : Γ → WholePlane Δ
  shared : ∀ γ, (system γ).diagonals
  binary : ∀ γ, (system γ).allWires
  support : ∀ γ, (system γ).supportLaw
  comparison : fullComparison system

namespace PlanarInput
variable {Γ : Type*} (P : PlanarInput Γ) {s d t A r ρ : ℕ} {U : ℝ}
  (hs : 0 < s) (hu : 40 ≤ U) (hsize : (s : ℝ) ≤ U)

def stations : StationFamily s U Γ where
  hs := hs
  hu := hu
  hsU := hsize
  Δ := P.Δ
  hull := P.hull
  pair := P.pair
  triple := P.triple
  system := P.system

def node (J : Type) [Fintype J] (L : ℕ) (c h : ℝ)
    (hd : 0 < d) (hdU : log d / log 2 ≤ U) (ht : (t : ℝ) ≤ 2 * U ^ 100) :
    NodePlane J s d t L U c h := by
  letI := P.inhabitedSystems
  let F := P.stations hs hu hsize
  exact F.node J L c h hd hdU ht (F.diagonals_of_whole P.shared d t)
    (F.comparison_of_whole P.comparison hd t)

variable {I H : Type} [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H]

def physical (ω : planeImage (P.stations hs hu hsize).chain d t)
    (c h : ℝ) (hr : 0 < r) (hc : c ≤ U)
    (hcard : (Fintype.card (Fin r × I) : ℝ) ≤ exp (c * log 2))
    (haux : (Fintype.card (Fin (packingBound A r s) × H) : ℝ) ≤ exp (h * log 2))
    (hrank : (ρ : ℝ) ≤ (Fintype.card (Fin r × I) : ℝ) *
      Fintype.card (Fin (packingBound A r s) × H) * (U ^ 500)⁻¹) :
    let F := P.stations hs hu hsize
    Q484.Tensor.PhysicalSystem s d t A ρ I H (imageSystem F.chain d t ω) F.scale
      (edgeExpense s (stationAbscissa s U) U c h) := by
  let F := P.stations hs hu hsize
  exact F.physicalBudget ω c h hr P.lower P.tree
    (F.localExtension_of_supportLaw P.support) (F.wireValues_of_allWires P.binary)
    hc hcard haux hrank

end PlanarInput
end
end Q484.Spectral
