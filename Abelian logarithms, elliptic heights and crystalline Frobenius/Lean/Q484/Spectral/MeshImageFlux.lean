import Q484.Spectral.MeshBoundaryTransfer
import Q484.Spectral.PlanarDirection
import Q484.Spectral.PlanarMeasure
import Q484.Tensor.ProbeImage

namespace Q484.Spectral
noncomputable section
open Real Filter Topology
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r R : ℕ} {J : Type} [Fintype J] {S : Type} [Fintype S]
open Q484.Tensor

variable (ok : ProbeImage → Prop)

def terminalImage (y : S → ℝ × ℝ) (K : OrdinarySystem S) (d : ℝ) : Prop :=
  ∃ f : ProbeImage, ok f ∧ ProbeNormal f.cost y K d

def MeshImageSample (y : S → ℝ × ℝ) (P : J → FixedPorts r R) (snap : ↥(latticeLocations P) → S)
    (N h : ℕ) (rate cost : ℝ) : Prop :=
  ∃ Y V : (∀ s, incidenceBasis snap (latticeBoundaryAlphabet P) s) → ℂ,
    Y ≠ 0 ∧
    (∀ z, Y z = 0 ∨ Y z = 1 ∨ Y z = -1) ∧
    (∀ {g : Fin r → ℝ} (c : PortChoice P g),
      Function.Bijective (fun z : {z // Y z ≠ 0} => (latticeMeshEquiv c snap z.val).2)) ∧
    (∀ z, ∃ p a : ℤ, Y z = V z + ((2 ^ ⌈rate * N⌉₊ * (p : ℝ) : ℝ) : ℂ) +
      (((a : ℝ) / 2 ^ h : ℝ) : ℂ) ∧ |(a : ℝ) / 2 ^ h| ≤ (2 : ℝ)^(-(rate * N))) ∧
    ∀ f : ProbeImage, ok f →
      f.cost S y (incidenceBasis snap (latticeBoundaryAlphabet P)) V ≤ cost

def MeshImageSequence (y : S → ℝ × ℝ) (P : ∀ R, J → FixedPorts r R)
    (snap : ∀ R, 0 < R → ↥(latticeLocations (P R)) → S)
    (N h : ℕ → ℕ)
    (rate cost : ℕ → ℝ) (C : ℝ) : Prop :=
  StrictMono N ∧ Tendsto N atTop atTop ∧ Tendsto rate atTop atTop ∧
  Tendsto (fun R => (log (2 + (h R : ℝ)) / log 2) / N R) atTop (𝓝 0) ∧
  ∀ᶠ R in atTop, ∃ hr : 0 < R,
    0 ≤ cost R ∧
    (∑ s, log (Fintype.card (incidenceBasis (snap R hr)
      (latticeBoundaryAlphabet (P R)) s)) / log 2) ≤ C * N R ∧
    MeshImageSample ok y (P R) (snap R hr) (N R) (h R) (rate R) (cost R)

variable (P : ∀ R, J → FixedPorts r R) (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)
    (i : J → Bool × ℝ → Fin r) {δ : ℝ} (hδ : 0 < δ)

def MeshImageFlux : Prop :=
  ∀ (N h : ℕ → ℕ) (rate cost : ℕ → ℝ) (C : ℝ),
    MeshImageSequence ok Subtype.val P (fun R hr => latticeMeshMap (P R) x origin hr hδ)
      N h rate cost C →
    ∃ loss : ℕ → ℝ, Tendsto (fun R => loss R / N R) atTop (𝓝 0) ∧
      ∀ᶠ R in atTop, meshFlux P x origin direction i directionMeasure δ R ≤ cost R + loss R

private theorem transferNormalBound (y : S → ℝ × ℝ) (D : S → Type) [∀ j, Fintype (D j)]
    (V : (∀ j, D j) → ℂ) (hv : V ≠ 0) (cost : ℝ)
    (hc : ∀ K d, terminalImage ok y K d → d * (log (K.value D V) / log 2) ≤ cost)
    (f : ProbeImage) (hf : ok f) (hn : ∃ K d, ProbeNormal f.cost y K d) :
    f.cost S y D V ≤ cost := by
  obtain ⟨K,d,hK⟩ := hn
  exact (hK.value D V hv).le.trans (hc K d ⟨f,hf,hK⟩)

theorem meshImageSample_of_boundary (y : S → ℝ × ℝ) (Q : J → FixedPorts r R)
    (snap : ↥(latticeLocations Q) → S) (N h : ℕ) (rate cost : ℝ)
    (hnormal : ∀ f : ProbeImage, ok f → ∃ K d, ProbeNormal f.cost y K d)
    (hzero : ∀ f : ProbeImage, ok f → ∀ (D : S → Type) [∀ s, Fintype (D s)],
      f.cost S y D 0 = 0)
    (hc : 0 ≤ cost)
    (hs : MeshBoundarySample Q snap (terminalImage ok y) N h rate cost) :
    MeshImageSample ok y Q snap N h rate cost := by
  obtain ⟨Y,V,hY,hsign,hbij,happrox,hcost⟩ := hs
  refine ⟨Y,V,hY,hsign,hbij,happrox,?_⟩
  intro f hf
  by_cases hv : V = 0
  · subst V
    rw [hzero f hf]
    exact hc
  · exact transferNormalBound ok y _ V hv _ hcost f hf (hnormal f hf)

theorem meshBoundaryFlux_of_image
    (hnormal : ∀ f : ProbeImage, ok f → ∃ K d, ProbeNormal f.cost
      (Subtype.val : ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ) → ℝ × ℝ) K d)
    (hzero : ∀ f : ProbeImage, ok f →
      ∀ (D : ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ) → Type) [∀ s, Fintype (D s)],
        f.cost _ Subtype.val D 0 = 0)
    (hflux : MeshImageFlux ok P x origin i hδ) :
    MeshBoundaryFlux P x origin direction i directionMeasure hδ (terminalImage ok Subtype.val) := by
  intro N h rate cost C hs
  obtain ⟨hN,hNt,hrt,hht,he⟩ := hs
  apply hflux N h rate cost C
  refine ⟨hN,hNt,hrt,hht,?_⟩
  filter_upwards [he] with R hR
  obtain ⟨hr,hc,hb,hSample⟩ := hR
  exact ⟨hr,hc,hb,meshImageSample_of_boundary ok Subtype.val (P R) _ _ _ _ _
    hnormal hzero hc hSample⟩

end
end Q484.Spectral
