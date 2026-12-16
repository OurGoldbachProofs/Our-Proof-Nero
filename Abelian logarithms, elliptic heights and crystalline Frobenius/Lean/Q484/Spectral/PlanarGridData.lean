import Q484.Spectral.MeshProbeComparison
import Q484.Spectral.PlanarDirectionFlux
import Q484.Spectral.DirectionChoice
import Q484.Spectral.DirectionChamber

namespace Q484.Spectral
open Real Filter MeasureTheory Topology
open scoped Classical
noncomputable section

structure PlanarGridData (w M A L l u : ℝ) where
  r : ℕ
  J : Type
  [finite : Fintype J]
  P : ∀ R, J → FixedPorts r R
  sites : ∀ R a, (P R a).sites = (P 0 a).sites
  dimensions : ∀ R a, (P R a).m = (P 0 a).m
  x : Fin r → ℝ × ℝ
  injective : Function.Injective x
  origin : ℝ × ℝ
  nonempty : ∀ e, (P 0 e).sites.Nonempty
  weight : w = ∑ e, (log ((P 0 e).m : ℝ) / log 2) *
    Q484.Tensor.δ (↑((P 0 e).sites.image x) : Set (ℝ × ℝ))
  b : ℕ
  q : ℕ
  ε : ℝ
  positive : 0 < q
  error : 0 ≤ ε
  small : log (1+3*ε) / log 2 < l
  divisible : (b : ℝ) / (b + (q : ℝ)) < u
  sample : ∀ δ : ℝ, ∀ hδ : 0 < δ,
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
            N (b*(R*N)) rate (gridUniformCost r R M A L l u (2 * meshLoad P R) δ T)

variable {w M A L l u : ℝ}

set_option maxHeartbeats 1500000 in
def PlanarGridData.toMesh (F : PlanarGridData w M A L l u) :
    MeshProbeData directionMeasure direction w M A L l u := by
  classical
  letI := F.finite
  choose i hm hi hmax using fun e => directionChoice
    (fun d j => direction d (F.x j)) (fun j => direction_measurable (F.x j))
    (F.P 0 e).sites (F.nonempty e)
  refine ⟨F.r,F.J,F.P,F.sites,F.dimensions,F.x,F.origin,i,F.nonempty,
    hi,hmax,hm,fun e => directionFluxIntegrable F.x _ (F.nonempty e),?_,
    F.b,F.q,F.ε,F.positive,F.error,F.small,F.divisible,?_⟩
  · refine F.weight.trans (Finset.sum_congr rfl fun e _ => ?_)
    exact congrArg (fun z => log ((F.P 0 e).m : ℝ) / log 2 * z)
      (directionFluxIntegral F.x _ (F.nonempty e)).symm
  · intro δ hδ
    obtain ⟨T, admissible, hT, boundary, sample⟩ := F.sample δ hδ
    exact ⟨T, admissible, hT, boundary i hm hi hmax, sample⟩

theorem planarGridComparison (w M A L a b : ℝ) (hM : 0 ≤ M) (hA : M ≤ A) (hL : 0 ≤ L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : a+b ≤ 2/3)
    (samples : ∀ η : ℝ, 0 < η → ∃ W : ℝ, 0 ≤ W ∧ ∀ l u : ℝ, a < l → b < u →
      l+u < 1 → Nonempty (PlanarGridData (w+3*W) (M+3*W+η) (A-M) (L+η) l u)) :
    (1-(a+b))*(w-M) ≤ (a+b)*(A-w) + L*patternEntropy (a+b) := by
  refine meshProbeComparison directionMeasure direction _ directionFlip_preserving
    direction_flip (fun v => directionIntegrable _ (fun b => (direction_continuous b v).continuousOn))
    direction_sub_le w M A L a b hM hA hL ha hb hr ?_
  intro η hη
  obtain ⟨W,hW,grid⟩ := samples η hη
  exact ⟨W,hW,fun s t hs ht hst => (grid s t hs ht hst).map PlanarGridData.toMesh⟩

end
end Q484.Spectral


