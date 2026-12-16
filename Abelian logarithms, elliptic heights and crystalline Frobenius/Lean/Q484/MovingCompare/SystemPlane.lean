import Q484.MovingCompare.PlaneSystem
import Q484.MovingCompare.SystemAssigned
import Q484.Spectral.NodePlaneFromSystems

namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral Real
open scoped Classical

noncomputable def planeOfNodes {s d t L A ρ : ℕ}
    {I H J : Type} [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H] [Fintype J]
    {U C B : ℝ} (plane : NodePlane J s d t L U C B)
    (hs : 0 < s) (hu : 8 ≤ U) (hsU : (s : ℝ) ≤ U)
    (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hdim : C + B ≤ (s : ℝ) + log d / log 2 + (U^100)⁻¹)
    (hgap : 1 ≤ (s : ℝ) - 2 * B)
    (assigned : ∀ ω, AssignedSystem (plane.φ ω) plane.a
      (edgeExpense s (stationAbscissa s U) U C B) I H A ρ) :
    PlaneSystem J I H s d t L A ρ U := by
  obtain ⟨h0,hend,hx,_,hmono⟩ := stationAbscissa_bounds hs hu hsU
  exact @PlaneSystem.mk J I H _ _ _ _ _ s d t L A ρ U plane.Ω plane.instΩ
    plane.diam plane.a plane.ha plane.haU plane.φ plane.ψ plane.unitφ plane.mono
    plane.restrict plane.unit plane.add plane.atg (stationAbscissa s U) C B hsU
    h0 hend hx hmono hdim hgap (edgeExpense_nonneg hC hB hend hmono)
    assigned plane.scalar plane.ideal plane.size

end Q484.MovingCompare

