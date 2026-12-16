import Q484.Spectral.FullDiagonal
import Q484.Tensor.ProbeImage
import Q484.Tensor.ProbeTriple
import Q484.Spectral.PlanarGridData

namespace Q484.Tensor
open Q484.Spectral Real MeasureTheory
noncomputable section
open scoped Classical
set_option synthInstance.maxSize 4096

def ProbeBoundary (ok : ProbeImage → Prop) {r : ℕ} {J : Type} [Fintype J]
    (P : ∀ R, J → FixedPorts r R) (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)
    (s : Finset (ℝ × ℝ)) (n : ℕ) (idx : ↥s ↪ Fin r) : Prop :=
  ∀ δ : ℝ, ∀ hδ : 0 < δ,
      let U := fun R => Sum.elim (P R) (triplePorts R s n idx)
      ∃ (T : ℝ) (admissible : OrdinarySystem ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ) → ℝ → Prop),
      0 ≤ T ∧
      (∀ i : (J ⊕ (Fin 3 × ProbeWire s n)) → Bool × ℝ → Fin r, (∀ e, Measurable (i e)) →
        (∀ e d, i e d ∈ (U 0 e).sites) →
        (∀ e d, ∀ j ∈ (U 0 e).sites, direction d (x j) ≤ direction d (x (i e d))) →
        MeshBoundaryFlux U x origin direction i directionMeasure hδ admissible) ∧
      ∀ R (hR : 0 < R) K d₀, admissible K d₀ →
        ∃ C : ProbeImage, ∃ H a, ProbeNormal C.cost (latticePhysical (U R) x origin) H a ∧
          ProbeNormal C.cost (fun y : ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ) => y.val) K d₀ ∧
          d₀ ≤ T ∧ ∀ o : Fin r → Fin R, ok (C.tile x origin o hR)

structure ProbeNetworkLaw (ok : ProbeImage → Prop) : Prop where
  normal : ∀ (f : ProbeImage), ok f → ∀ (S : Type) [Fintype S] [Nontrivial S]
    (x : S → ℝ × ℝ), ∃ Q t, ProbeNormal f.cost x Q t
  wire : ∀ (f : ProbeImage), ok f → ∀ {r : ℕ} (x : Fin r → ℝ × ℝ)
    (i j : Fin r), i ≠ j →
      f.cost (Fin r) x (fun u => u ∈ ({i,j} : Finset (Fin r)) → ZMod 2)
        (fullDiagonal (({i,j} : Finset (Fin r)) : Set (Fin r)) (ZMod 2)) =
          f.metric (x i) (x j)
  boundary : ∀ {r : ℕ} [Nontrivial (Fin r)] {J : Type} [Fintype J]
    (P : ∀ R, J → FixedPorts r R) (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)
    (s : Finset (ℝ × ℝ)) (n : ℕ) (idx : ↥s ↪ Fin r),
    Function.Injective x → (∀ R j, (P R j).sites = (P 0 j).sites) →
    (∀ R j, (P R j).m = (P 0 j).m) → (∀ j, (P 0 j).sites.Nonempty) →
    ProbeBoundary ok P x origin s n idx

end
end Q484.Tensor

