import Q484.Local.AmbientInverse
import Q484.AddGauss.UniqueAux

open Filter Topology Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj
namespace Q484.AddGauss
attribute [local instance] VectorExtension.ambientTopology
set_option maxHeartbeats 1500000

variable (p : ℕ) [Fact p.Prime] {L : Type} [NontriviallyNormedField L]
  [CompleteSpace L] [CharZero L] [NormedAlgebra ℚ_[p] L] {n : ℕ}

include p
theorem axis_unique {K : Type} [Field K] [Algebra K L] {A : AbelianVariety K}
    (E : VectorExtension A) (c : E.parameters (Fin n)) (good : E.goodParameters c)
    (e : (Fin n → L) → E.ambientPoints L) (he : ContinuousAt e 0) (he0 : e 0 = 0)
    (headd : ∀ᶠ z in 𝓝 (0 : (Fin n → L) × (Fin n → L)), e (z.1 + z.2) = e z.1 + e z.2)
    (heder : HasFDerivAt (E.ambientCoord c ∘ e) (ContinuousLinearMap.id L (Fin n → L)) 0)
    (han : AnalyticAt L (E.ambientCoord c ∘ e) 0)
    (i : Fin n) (a : L → E.ambientPoints L) (ha : ContinuousAt a 0) (ha0 : a 0 = 0)
    (haadd : ∀ᶠ z in 𝓝 (0 : L × L), a (z.1 + z.2) = a z.1 + a z.2)
    (hader : HasDerivAt (E.ambientCoord c ∘ a) (Pi.single i 1) 0) :
    ∀ᶠ z in 𝓝 0, a z = e (Pi.single i z) := by
  letI : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  obtain ⟨r, _, _, hr, _⟩ := ambientInverse p (L := L) E c
    (fun x y => IsUltrametricDist.norm_add_le_max x y) good
  exact unique_aux p (E.ambientCoord c) r hr e he he0 headd heder han i a ha ha0 haadd hader

end Q484.AddGauss

