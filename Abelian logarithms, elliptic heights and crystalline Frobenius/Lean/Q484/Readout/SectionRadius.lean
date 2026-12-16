import Q484.Readout.JetRadius
import Q484.Readout.GridJetValues
import Q484.Readout.AlgebraicJet
import Q484.Readout.SectionFlow
import Q484.Readout.ChartOrbit
import Q484.Readout.GridTube

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology Classical
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.TangentBase
noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} (h : complexExponential E exp)
    {n : ℕ} (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ]
      (Fin n → ℂ))
    (D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U))
    (hD : ∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
      ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
        sectionValue C.U (D i s) y.toMul.left hy)

set_option maxHeartbeats 2400000

include h in
theorem sectionAt_differentiable (x : fieldRows E.total ℂ) (s : Γ(E.total.left, C.U))
    {R : ℝ} (hm : ∀ z : Fin n → ℂ, ‖z‖ < R →
      (x + exp (t.symm z)).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U) :
    DifferentiableOn ℂ (fun z => sectionAt C s (x + exp (t.symm z))) (Metric.ball 0 R) := by
  intro z hz
  let y := x + exp (t.symm z)
  have hy := hm z (by simpa using hz)
  have ha := sectionAt_analytic C h t y hy s
  have hd : DifferentiableAt ℂ (fun w => sectionAt C s (y + exp (t.symm w))) (z - z) := by
    rw [sub_self]
    exact ha.differentiableAt
  have hd' := hd.comp (f := fun w => w - z) z ((differentiableAt_id (𝕜 := ℂ)).sub_const z)
  apply DifferentiableAt.differentiableWithinAt
  convert hd' using 1
  funext w
  change sectionAt C s (x + exp (t.symm w)) =
    sectionAt C s (y + exp (t.symm (w - z)))
  dsimp [y]
  rw [add_assoc, ← map_add, ← map_add, show z + (w - z) = w by abel]

include h hD in
theorem sectionJet_radius (σ : L →ₐ[K] ℂ) (x : fieldRows E.total L)
    (hx : x.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U) (s : Γ(E.total.left, C.U))
    {R W : ℝ} (hm : ∀ z : Fin n → ℂ, ‖z‖ < R →
      (restrictPoints E.total (embeddingArrow σ) x + exp (t.symm z)).toMul.left
        (⊥ : PrimeSpectrum ℂ) ∈ C.U)
    (hb : ∀ z : Fin n → ℂ, ‖z‖ < R → ‖sectionAt C s
      (restrictPoints E.total (embeddingArrow σ) x + exp (t.symm z))‖ ≤ W)
    (z : Fin n → ℂ) (hz : ‖z‖ < R) :
    HasSum (fun k => σ (sectionJet C D x hx s k) * ∏ i, z i ^ k i)
      (sectionAt C s (restrictPoints E.total (embeddingArrow σ) x + exp (t.symm z))) := by
  let y := restrictPoints E.total (embeddingArrow σ) x
  have hy := chartOrbit_mem C σ x hx
  refine algebraicJet_radius σ.toRingHom D (fun a => sectionValue C.U a x.toMul.left hx)
    (fun a w => sectionAt C a (y + exp (t.symm w))) ?_
    (sectionAt_directional C h t y hy D hD) s (sectionAt_analytic C h t y hy s)
    (sectionAt_differentiable C h t y s hm) (W := W)
    (fun w hw => hb w (by simpa using hw)) z hz
  intro a
  simp only [map_zero, add_zero, sectionAt, y, dif_pos hy]
  exact sectionValue_embedding σ.toRingHom C.U a x.toMul.left hx

end
end Q484.Readout
