import Q484.Spectral.MeshBoundaryTransfer

namespace Q484.Spectral
open Real Filter MeasureTheory Topology
open scoped Classical
noncomputable section

structure MeshProbeData {D : Type} [MeasurableSpace D] (μ : Measure D)
    (g : D → (ℝ × ℝ) →ₗ[ℝ] ℝ) (w M A L l u : ℝ) where
  r : ℕ
  J : Type
  [finite : Fintype J]
  P : ∀ R, J → FixedPorts r R
  sites : ∀ R a, (P R a).sites = (P 0 a).sites
  dimensions : ∀ R a, (P R a).m = (P 0 a).m
  x : Fin r → ℝ × ℝ
  origin : ℝ × ℝ
  i : J → D → Fin r
  nonempty : ∀ e, (P 0 e).sites.Nonempty
  member : ∀ e d, i e d ∈ (P 0 e).sites
  largest : ∀ e d, ∀ j ∈ (P 0 e).sites, g d (x j) ≤ g d (x (i e d))
  measurable : ∀ e, Measurable (i e)
  integrable : ∀ e, Integrable (fun d => (P 0 e).sites.sup' (nonempty e) (fun j => g d (x j))) μ
  weight : w = ∑ e, (log ((P 0 e).m : ℝ) / log 2) *
      ∫ d, (P 0 e).sites.sup' (nonempty e) (fun j => g d (x j)) ∂μ
  b : ℕ
  q : ℕ
  ε : ℝ
  positive : 0 < q
  error : 0 ≤ ε
  small : log (1+3*ε) / log 2 < l
  divisible : (b : ℝ) / (b + (q : ℝ)) < u
  sample : ∀ δ : ℝ, ∀ hδ : 0 < δ,
    ∃ (T : ℝ) (admissible : OrdinarySystem ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ) → ℝ → Prop),
      0 ≤ T ∧ MeshBoundaryFlux P x origin g i μ hδ admissible ∧
      ∀ R (hr : 0 < R),
        let N : ℕ := R^(r+2)
        let rate := sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε)) (meshLoad P R) R
        0 < rate * N →
          MeshBoundarySample (P R) (latticeMeshMap (P R) x origin hr hδ) admissible
            N (b*(R*N)) rate (gridUniformCost r R M A L l u (2 * meshLoad P R) δ T)

end
end Q484.Spectral

