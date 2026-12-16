import Q484.Spectral.MeshImageFlux
import Q484.Spectral.MeshChamberSupport
import Q484.Spectral.ApproximationNonzero

namespace Q484.Spectral
open Real Filter Topology Q484.Tensor
open scoped Classical
noncomputable section
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r : ℕ} {J : Type} [Fintype J] {P : ∀ R, J → FixedPorts r R}
    {x : Fin r → ℝ × ℝ} {i : J → Bool × ℝ → Fin r}
    (ok : ProbeImage → Prop) (H : MeshChamberData P x direction i)
    (origin : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ)

def chamberSample {S : Type} [Fintype S] (y : S → ℝ × ℝ) (R : ℕ)
    (snap : ↥(latticeLocations (P R)) → S) (N h : ℕ) (rate cost C : ℝ) : Prop :=
    let D := incidenceBasis snap (latticeBoundaryAlphabet (P R))
    0 ≤ cost ∧
    (∑ s, log (Fintype.card (D s)) / log 2) ≤ C * N ∧
    ∃ Y V : (∀ s, D s) → ℂ, Y ≠ 0 ∧ V ≠ 0 ∧
      (∀ z, Y z = 0 ∨ Y z = 1 ∨ Y z = -1) ∧
      (∀ d (hd : ∀ v ∈ directionWalls x, direction d v ≠ 0),
        Function.Bijective (fun z : {z // Y z ≠ 0} =>
          (latticeMeshEquiv (H.choice R d hd) snap z.val).2)) ∧
      (∀ z, ∃ p a : ℤ, Y z = V z + ((2 ^ ⌈rate * N⌉₊ * (p : ℝ) : ℝ) : ℂ) +
        (((a : ℝ) / 2 ^ h : ℝ) : ℂ) ∧ |(a : ℝ) / 2 ^ h| ≤ (2 : ℝ)^(-(rate * N))) ∧
      ∀ f : ProbeImage, ok f → f.cost S y D V ≤ cost

private theorem mkChamberSample {S : Type} [Fintype S] (y : S → ℝ × ℝ) (R : ℕ)
    (snap : ↥(latticeLocations (P R)) → S) (N h : ℕ) (rate cost C : ℝ)
    (hc : 0 ≤ cost)
    (hb : (∑ s, log (Fintype.card (incidenceBasis snap
      (latticeBoundaryAlphabet (P R)) s)) / log 2) ≤ C * N)
    (hs : MeshImageSample ok y (P R) snap N h rate cost)
    (hrate : 2 ≤ rate * N) : chamberSample ok H y R snap N h rate cost C := by
  obtain ⟨Y,V,hY,hsign,hbij,happrox,hcost⟩ := hs
  refine ⟨hc,hb,Y,V,hY,approximation_nonzero hY hsign happrox hrate,hsign,?_,happrox,hcost⟩
  exact fun d hd => hbij (H.choice R d hd)

def chamberImageSequence (N h : ℕ → ℕ) (rate cost : ℕ → ℝ) (C : ℝ) : Prop :=
  StrictMono N ∧ Tendsto N atTop atTop ∧ Tendsto rate atTop atTop ∧
  Tendsto (fun R => (log (2 + (h R : ℝ)) / log 2) / N R) atTop (𝓝 0) ∧
  ∀ᶠ R in atTop, ∃ hr : 0 < R,
    chamberSample ok H Subtype.val R (latticeMeshMap (P R) x origin hr hδ)
      (N R) (h R) (rate R) (cost R) C

theorem chamberImageSequence_of_mesh (N h : ℕ → ℕ) (rate cost : ℕ → ℝ) (C : ℝ)
    (seq : MeshImageSequence ok Subtype.val P (fun R hr => latticeMeshMap (P R) x origin hr hδ)
      N h rate cost C) : chamberImageSequence ok H origin hδ N h rate cost C := by
  obtain ⟨hN,hNt,hrt,hht,he⟩ := seq
  refine ⟨hN,hNt,hrt,hht,?_⟩
  filter_upwards [he, hNt.eventually (eventually_ge_atTop 1),
    hrt.eventually (eventually_ge_atTop 2)] with R hR h1 h2
  obtain ⟨hr,hc,hb,hs⟩ := hR
  have hN1 : (1:ℝ) ≤ N R := by exact_mod_cast h1
  have hrate : 2 ≤ rate R * N R :=
    h2.trans (le_mul_of_one_le_right (by linarith) hN1)
  exact ⟨hr,mkChamberSample ok H Subtype.val R _ _ _ _ _ C hc hb hs hrate⟩

end
end Q484.Spectral
