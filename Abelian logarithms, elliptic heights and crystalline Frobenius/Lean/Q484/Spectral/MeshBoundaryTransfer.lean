import Q484.Spectral.MeshFlux
import Q484.Spectral.GridBoundarySequence
import Q484.Spectral.LatticeProbeTwoLosses

namespace Q484.Spectral
open Real Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {D : Type} [MeasurableSpace D] {J : Type} [Fintype J] {r : ℕ}
  (P : ∀ R, J → FixedPorts r R) (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)
  (g : D → (ℝ × ℝ) →ₗ[ℝ] ℝ) (i : J → D → Fin r) (μ : Measure D)
  {δ : ℝ} (hδ : 0 < δ)
  (admissible : OrdinarySystem ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ) → ℝ → Prop)

/-- Fixed-terminal boundary-flux input of ATG Lemma 7.1. The admissible
tests must include every positive-scale nonexpansive terminal image. -/
def MeshBoundaryFlux : Prop :=
  ∀ (N h : ℕ → ℕ) (rate cost : ℕ → ℝ) (C : ℝ),
    MeshBoundarySequence P (fun R hr => latticeMeshMap (P R) x origin hr hδ)
      admissible N h rate cost C →
    ∃ loss : ℕ → ℝ, Tendsto (fun R => loss R / N R) atTop (𝓝 0) ∧
      ∀ᶠ R in atTop, meshFlux P x origin g i μ δ R ≤ cost R + loss R

set_option maxHeartbeats 1600000 in
theorem meshBoundaryTransfer
    (boundary : MeshBoundaryFlux P x origin g i μ hδ admissible)
    (b q : ℕ) (ε l u M A L T : ℝ)
    (hs : ∀ R a, (P R a).sites = (P 0 a).sites)
    (hm : ∀ R a, (P R a).m = (P 0 a).m)
    (hq : 0 < q) (he : 0 ≤ ε) (hl : log (1+3*ε) / log 2 < l)
    (hu : (b : ℝ) / (b + (q : ℝ)) < u)
    (hl0 : 0 ≤ l) (hu0 : 0 ≤ u) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hL : 0 ≤ L) (hT : 0 ≤ T) :
    let N := fun R : ℕ => R^(r+2)
    let rate := fun R : ℕ => sweepCommonRate (u*q-(1-u)*b)
      ((2 : ℝ)^(-l)*(1+3*ε)) (meshLoad P R) R
    let snap := fun R hr => latticeMeshMap (P R) x origin hr hδ
    (∀ R (hr : 0 < R), 0 < rate R * N R →
      MeshBoundarySample (P R) (snap R hr) admissible (N R) (b*(R*N R)) (rate R)
        (gridUniformCost r R M A L l u (2 * meshLoad P R) δ T)) →
    ∃ loss : ℕ → ℝ, Tendsto (fun R => loss R / (R : ℝ)^(r+2)) atTop (𝓝 0) ∧
      ∀ᶠ R in atTop, meshFlux P x origin g i μ δ R ≤
        gridUniformCost r R M A L l u (2 * meshLoad P 0) δ T + loss R := by
  intro N rate snap sample
  have cert := gridBoundarySequence P x origin hδ admissible b q ε l u M A L T
    hs hm hq he hl hu hl0 hu0 hM hA hL hT sample
  obtain ⟨loss, hsmall, hbound⟩ := boundary _ _ _ _ _ cert
  exact ⟨loss, by simpa only [Nat.cast_pow] using hsmall, hbound⟩

end
end Q484.Spectral
