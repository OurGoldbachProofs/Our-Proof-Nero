import Q484.Spectral.MeshBoundarySample
import Q484.Spectral.GridUniformNonneg

namespace Q484.Spectral
open Real Filter Topology
open scoped Classical
noncomputable section

variable {r : ℕ} {J : Type} [Fintype J]

def meshLoad (P : ∀ R, J → FixedPorts r R) (R : ℕ) : ℝ :=
  ∑ a, ((P R a).sites.card : ℝ) * r * (P R a).m

theorem meshLoad_fixed (P : ∀ R, J → FixedPorts r R)
    (hs : ∀ R a, (P R a).sites = (P 0 a).sites)
    (hm : ∀ R a, (P R a).m = (P 0 a).m) (R : ℕ) :
    meshLoad P R = meshLoad P 0 :=
  Finset.sum_congr rfl fun a _ => by rw [hs R a, hm R a]

theorem meshLoad_nonneg (P : ∀ R, J → FixedPorts r R) (R : ℕ) : 0 ≤ meshLoad P R :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

set_option maxHeartbeats 1600000 in
theorem gridBoundarySequence (P : ∀ R, J → FixedPorts r R)
    (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ)
    (admissible : OrdinarySystem ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ) → ℝ → Prop)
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
    MeshBoundarySequence P snap admissible N (fun R => b*(R*N R)) rate
      (fun R => gridUniformCost r R M A L l u (2 * meshLoad P 0) δ T) (meshLoad P 0) := by
  intro N rate snap sample
  refine meshBoundarySequence P snap admissible b q ε l u _ hs hm hq he hl hu ?_
  intro R hr hp
  have hc := meshLoad_nonneg P 0
  refine ⟨gridUniformCost_nonneg _ _ _ _ _ _ _ _ _ _ hr hM hA hL hl0 hu0
    (mul_nonneg (by norm_num) hc) hδ.le hT, ?_⟩
  have hv := sample R hr hp
  rw [meshLoad_fixed P hs hm R] at hv
  exact hv

end
end Q484.Spectral

