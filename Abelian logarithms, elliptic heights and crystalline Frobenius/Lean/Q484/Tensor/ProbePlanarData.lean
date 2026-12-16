import Q484.Tensor.ProbeTripleDirection
import Q484.Tensor.ProbeTripleWeight
import Q484.Spectral.PlanarGridData

namespace Q484.Tensor
open Q484.Spectral Real MeasureTheory
open scoped Classical
noncomputable section

variable {r : ℕ} {J : Type} [Fintype J]

def ProbePlanarSamples (P : ∀ R, J → FixedPorts r R) (x : Fin r → ℝ × ℝ)
    (origin : ℝ × ℝ) (b q : ℕ) (ε M A L W η l u : ℝ) : Prop :=
  ∀ δ : ℝ, ∀ hδ : 0 < δ,
    ∃ (T : ℝ) (admissible : OrdinarySystem ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ) → ℝ → Prop),
      0 ≤ T ∧
      (∀ i : J → Bool × ℝ → Fin r, (∀ e, Measurable (i e)) →
        (∀ e d, i e d ∈ (P 0 e).sites) →
        (∀ e d, ∀ j ∈ (P 0 e).sites, direction d (x j) ≤ direction d (x (i e d))) →
        MeshBoundaryFlux P x origin direction i directionMeasure hδ admissible) ∧
      ∀ R (hr : 0 < R),
        let N : ℕ := R^(r+2)
        let rate := sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε)) (meshLoad P R) R
        0 < rate * N →
          MeshBoundarySample (P R) (latticeMeshMap (P R) x origin hr hδ) admissible
            N (b*(R*N)) rate (gridUniformCost r R (M+η+3*W) ((A+η)-(M+η)) (L+η) l u (2 * meshLoad P R) δ T)

set_option maxHeartbeats 1600000 in
theorem probePlanarData {b q : ℕ} {ε w M A L W η l u : ℝ}
    (P : ∀ R, J → FixedPorts r R) (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)
    (s : Finset (ℝ × ℝ)) (n : ℕ) (idx : ↥s ↪ Fin r)
    (hs : ∀ R a, (P R a).sites = (P 0 a).sites)
    (hm : ∀ R a, (P R a).m = (P 0 a).m)
    (hn : ∀ a, (P 0 a).sites.Nonempty)
    (hxi : Function.Injective x) (hx : ∀ p, x (idx p) = p.val)
    (hw : (∑ e, (log ((P 0 e).m : ℝ) / log 2) * δ (x '' ↑(P 0 e).sites)) = w)
    (hW : W = probeWeight s n cartesianLength)
    (hq : 0 < q) (he : 0 ≤ ε) (hsmall : log (1+3*ε) / log 2 < l)
    (hdiv : (b : ℝ) / (b + (q : ℝ)) < u)
    (sample : ProbePlanarSamples (fun R => Sum.elim (P R) (triplePorts R s n idx))
      x origin b q ε M A L W η l u) :
    Nonempty (PlanarGridData (w+3*W) (M+3*W+η) (A-M) (L+η) l u) := by
  refine ⟨⟨r, J ⊕ (Fin 3 × ProbeWire s n),
    (fun R => Sum.elim (P R) (triplePorts R s n idx)),
    tripleJoin_sites s n idx P hs, tripleJoin_dimensions s n idx P hm,
    x, hxi, origin, tripleJoin_nonempty s n idx P hn, ?_,
    b, q, ε, hq, he, hsmall, hdiv, ?_⟩⟩
  · rw [hW]
    simpa only [Finset.coe_image] using (probeTripleWeightδ (P 0) x s n idx hx hw).symm
  · unfold ProbePlanarSamples at sample
    rw [show M+η+3*W = M+3*W+η by ring, show A+η-(M+η) = A-M by ring] at sample
    exact sample

end
end Q484.Tensor
