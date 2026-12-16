import Q484.Upper.NodeData
import Q484.Upper.EdgeNonneg
import Q484.Spectral.StationAbscissa

namespace Q484.Upper
open Q484.Spectral Real
open scoped Classical

structure NodePlane (J : Type) [Fintype J] (s d t L : ℕ) (U C H : ℝ) where
  Ω : Type
  [instΩ : Nonempty Ω]
  diam : ℝ
  a : ℝ
  ha : 0 < a
  haU : a ≤ U ^ 2
  φ : Ω → SiteTensor s d t → ℝ
  ψ : Ω → (((i : ChainSites s) → ((Fin (2 * L + 1) × Bool) × J) × siteBasis s d t i) → ℂ) → ℝ
  unitφ : Ω → ((ChainSites s → Unit) → ℂ) → ℝ
  mono : ∀ ω (A : ∀ i, Matrix (siteBasis s d t i) (((Fin (2 * L + 1) × Bool) × J) × siteBasis s d t i) ℂ) V,
      φ ω (contractSites A V) ≤ ψ ω V
  restrict : ∀ ω (A : ∀ i, Matrix Unit (siteBasis s d t i) ℂ) V,
      unitφ ω (contractSites A V) ≤ φ ω V
  unit : ∀ ω (c : ℂ), c ≠ 0 → unitφ ω (fun _ => c) = 1
  add : ∀ ω V, ψ ω (blockTensor V) = ∑ j, φ ω (V j)
  atg : twoErrorAt (identityPower s d t) (planeValue φ a) diam a
  scalar : ∀ ω (M : ∀ i, Matrix (siteBasis s d t i) (siteBasis s d t i) ℂ) V,
      φ ω (contractSites M V) ≤ φ ω V
  ideal : Nonempty (IdealEdges φ a U (stationAbscissa s U))
  size :
    let A := diam * (t * (3 * (s : ℝ) + 2 * (log d / log 2)))
    let w := planeValue φ a (identityPower s d t)
    0 ≤ w + A ∧ w + A ≤ U^102

attribute [instance] NodePlane.instΩ
end Q484.Upper
