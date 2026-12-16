import Q484.Spectral.ChamberImageSequence
import Q484.Spectral.NetworkLawImages
import Q484.Spectral.MeshLegFlux
import Q484.Spectral.MeshInputCoordinate

namespace Q484.Spectral
open Real Filter Topology Q484.Tensor MeasureTheory
open scoped Classical
noncomputable section
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r : ℕ} {J : Type} [Fintype J]

def chamberLegFlux (P : ∀ R, J → FixedPorts r R) (x : Fin r → ℝ × ℝ)
    (origin : ℝ × ℝ) (i : J → Bool × ℝ → Fin r) (δ : ℝ) (R : ℕ) :=
  ∫ d, ∑ z : MeshInputLeg P i R d,
    direction d (sweepSnap δ ((R:ℝ)⁻¹ • latticePoint x origin z.2.2.2.val)) *
      (log (Fintype.card (ZMod (P R z.1).m) : ℝ) / log 2) ∂directionMeasure

theorem chamberLegFlux_eq (P : ∀ R, J → FixedPorts r R) (x : Fin r → ℝ × ℝ)
    (origin : ℝ × ℝ) (i : J → Bool × ℝ → Fin r) (δ : ℝ) (R : ℕ)
    (hs : ∀ a, (P R a).sites = (P 0 a).sites) (hm : ∀ a, (P R a).m = (P 0 a).m) :
    meshFlux P x origin direction i directionMeasure δ R = chamberLegFlux P x origin i δ R := by
  unfold meshFlux chamberLegFlux
  apply integral_congr_ae
  exact Eventually.of_forall (fun d => meshLegFlux P x origin i δ R d hs hm)

/-- ATG Lemma 7.1 specialized to the finite planar mesh, with bounds on
global nonexpansive images after the CAT(0) extension on page 22. -/
def chamberLegFluxLaw (ok : ProbeImage → Prop) : Prop :=
  ∀ {r : ℕ} [Nontrivial (Fin r)] {J : Type} [Fintype J]
    (P : ∀ R, J → FixedPorts r R) (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)
    (i : J → Bool × ℝ → Fin r) {δ : ℝ} (hδ : 0 < δ)
    (H : MeshChamberData P x direction i), (∀ e, Measurable (i e)) →
    (∀ v ∈ directionWalls x, v ≠ 0) →
    (∀ d e, (∀ v ∈ directionWalls x, direction d v ≠ 0) →
      (∀ v ∈ directionWalls x, direction e v ≠ 0) →
      (∀ v ∈ directionWalls x, direction d v < 0 ↔ direction e v < 0) →
      (fun a => i a d) = fun a => i a e) →
    ∀ (N h : ℕ → ℕ) (rate cost : ℕ → ℝ) (C : ℝ),
    chamberImageSequence ok H origin hδ N h rate cost C →
    ∃ loss : ℕ → ℝ, Tendsto (fun R => loss R / N R) atTop (𝓝 0) ∧
      ∀ᶠ R in atTop, chamberLegFlux P x origin i δ R ≤ cost R + loss R

theorem terminalFluxOfLegs (ok : ProbeImage → Prop) (flux : chamberLegFluxLaw ok) :
    terminalFluxLaw ok := by
  intro r _ J _ P x origin i δ hδ H hi hm N h rate cost C seq
  obtain ⟨loss,small,bound⟩ := flux P x origin i hδ H hi
    (directionWalls_ne_zero x H.injective) H.sameStar N h rate cost C
    (chamberImageSequence_of_mesh ok H origin hδ N h rate cost C seq)
  refine ⟨loss,small,?_⟩
  filter_upwards [bound] with R hR
  rw [chamberLegFlux_eq P x origin i δ R (H.sites R) (hm R)]
  exact hR

end
end Q484.Spectral
