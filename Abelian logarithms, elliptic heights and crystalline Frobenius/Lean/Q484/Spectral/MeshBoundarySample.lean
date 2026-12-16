import Q484.Spectral.LatticeActualRate
import Q484.Spectral.LatticeHeightRate
import Q484.Spectral.LatticeMeshBits
import Q484.Spectral.LatticeMeshProjection
import Q484.Spectral.LatticeMesh
import Q484.Spectral.OrdinarySystem

namespace Q484.Spectral
noncomputable section
open Real Filter Topology
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r R : ℕ} {J : Type} [Fintype J] {S : Type} [Fintype S]

def MeshBoundarySample (P : J → FixedPorts r R) (snap : ↥(latticeLocations P) → S)
    (admissible : OrdinarySystem S → ℝ → Prop) (N h : ℕ) (rate cost : ℝ) : Prop :=
  ∃ Y V : (∀ s, incidenceBasis snap (latticeBoundaryAlphabet P) s) → ℂ,
    Y ≠ 0 ∧
    (∀ z, Y z = 0 ∨ Y z = 1 ∨ Y z = -1) ∧
    (∀ {g : Fin r → ℝ} (c : PortChoice P g),
      Function.Bijective (fun z : {z // Y z ≠ 0} => (latticeMeshEquiv c snap z.val).2)) ∧
    (∀ z, ∃ p a : ℤ, Y z = V z + ((2 ^ ⌈rate * N⌉₊ * (p : ℝ) : ℝ) : ℂ) +
      (((a : ℝ) / 2 ^ h : ℝ) : ℂ) ∧ |(a : ℝ) / 2 ^ h| ≤ (2 : ℝ)^(-(rate * N))) ∧
    ∀ K d, admissible K d →
      d * (log (K.value (incidenceBasis snap (latticeBoundaryAlphabet P)) V) / log 2) ≤ cost

def MeshBoundarySequence (P : ∀ R, J → FixedPorts r R)
    (snap : ∀ R, 0 < R → ↥(latticeLocations (P R)) → S)
    (admissible : OrdinarySystem S → ℝ → Prop) (N h : ℕ → ℕ)
    (rate cost : ℕ → ℝ) (C : ℝ) : Prop :=
  StrictMono N ∧ Tendsto N atTop atTop ∧ Tendsto rate atTop atTop ∧
  Tendsto (fun R => (log (2 + (h R : ℝ)) / log 2) / N R) atTop (𝓝 0) ∧
  ∀ᶠ R in atTop, ∃ hr : 0 < R,
    0 ≤ cost R ∧
    (∑ s, log (Fintype.card (incidenceBasis (snap R hr)
      (latticeBoundaryAlphabet (P R)) s)) / log 2) ≤ C * N R ∧
    MeshBoundarySample (P R) (snap R hr) admissible (N R) (h R) (rate R) (cost R)

theorem meshBoundarySequence (P : ∀ R, J → FixedPorts r R)
    (snap : ∀ R, 0 < R → ↥(latticeLocations (P R)) → S)
    (admissible : OrdinarySystem S → ℝ → Prop)
    (b q : ℕ) (ε l u : ℝ) (cost : ℕ → ℝ)
    (hs : ∀ R a, (P R a).sites = (P 0 a).sites)
    (hm : ∀ R a, (P R a).m = (P 0 a).m)
    (hq : 0 < q) (he : 0 ≤ ε) (hl : log (1+3*ε) / log 2 < l)
    (hu : (b : ℝ) / (b + (q : ℝ)) < u) :
    let N := fun R : ℕ => R^(r+2)
    let rate := fun R : ℕ => sweepCommonRate (u*q-(1-u)*b)
      ((2 : ℝ)^(-l)*(1+3*ε)) (∑ a, ((P R a).sites.card : ℝ) * r * (P R a).m) R
    (∀ R (hr : 0 < R), 0 < rate R * N R → 0 ≤ cost R ∧
      MeshBoundarySample (P R) (snap R hr) admissible (N R) (b*(R*N R)) (rate R) (cost R)) →
    MeshBoundarySequence P snap admissible N (fun R => b*(R*N R)) rate cost
      (∑ a, ((P 0 a).sites.card : ℝ) * r * (P 0 a).m) := by
  intro N rate sample
  obtain ⟨hrate,hpos,hheight⟩ := latticeActualRate P b q ε l u hs hm hq he hl hu
  refine ⟨latticeScale_strictMono r, latticeScale_atTop r, hrate, hheight, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ), hpos] with R hr hp
  obtain ⟨hc,hv⟩ := sample R hr hp
  refine ⟨hr, hc, (latticeMeshBits (P R) (snap R hr)).trans ?_, hv⟩
  unfold N
  simp only [Nat.cast_pow, hs, hm, le_refl]

end
end Q484.Spectral
