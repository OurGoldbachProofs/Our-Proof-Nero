import Q484.Spectral.PlanarInput

namespace Q484.Spectral.PlanarInput
open Q484.Upper Q484.Criterion Q484.MovingCompare Real
open scoped Classical
noncomputable section
variable {Γ : Type*} (P : PlanarInput Γ) {s d t A r ρ : ℕ} {U : ℝ}
  {I H : Type} [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H]

/- A single node spectrum works simultaneously for all choices of I,H,A,ρ.
The dimensions and multiplicities may change with the summand. -/
set_option maxHeartbeats 1800000 in
def assigned (hs : 0 < s) (hu : 40 ≤ U) (hsize : (s : ℝ) ≤ U)
    (J : Type) [Fintype J] (L : ℕ) (c h : ℝ)
    (hd : 0 < d) (hdU : log d / log 2 ≤ U) (ht : (t : ℝ) ≤ 2 * U ^ 100)
    (hr : 0 < r) (hc : c ≤ U)
    (hcard : (Fintype.card (Fin r × I) : ℝ) ≤ exp (c * log 2))
    (haux : (Fintype.card (Fin (packingBound A r s) × H) : ℝ) ≤ exp (h * log 2))
    (hrank : (ρ : ℝ) ≤ (Fintype.card (Fin r × I) : ℝ) *
      Fintype.card (Fin (packingBound A r s) × H) * (U ^ 500)⁻¹) :
    let N := P.node hs hu hsize J L c h hd hdU ht
    ∀ ω : N.Ω, AssignedSystem (N.φ ω) N.a
      (edgeExpense s (stationAbscissa s U) U c h) I H A ρ := by
  intro N ω
  exact StationFamily.assigned
    (P.physical (A := A) (I := I) (H := H) (ρ := ρ) (d := d) (t := t)
      hs hu hsize ω c h hr hc hcard haux hrank)

end
end Q484.Spectral.PlanarInput

