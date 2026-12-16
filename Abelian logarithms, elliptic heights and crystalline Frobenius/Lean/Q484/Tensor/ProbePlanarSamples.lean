import Q484.Tensor.ProbeReadSample
import Q484.Tensor.ProbePortData
import Q484.Tensor.ProbePlanarData

namespace Q484.Tensor
open Q484.Spectral Real MeasureTheory
open scoped Classical
noncomputable section
attribute [local instance] FixedPorts.positive
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

theorem probePlanarSamples [ProbeMeshInput] {r : ℕ} {J : Type} [Fintype J]
    (P : ∀ R, J → FixedPorts r R) (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)
    (s : Finset (ℝ × ℝ)) (n : ℕ) (idx : ↥s ↪ Fin r)
    (I : Set (Fin r)) [Fintype ↥I] [Nonempty ↥I]
    (b q : ℕ) (ε M A L η l u : ℝ) (ok : ProbeImage → Prop) (vZ vE vG vJ : ProbeImage → ℝ)
    (D : ProbePortData P x I b q ε ok vZ vE vG)
    (hq : 0 < q) (hu : (b : ℝ) / (b + (q : ℝ)) < u) (hl : log (1+3*ε) / log 2 < l)
    (hM : 0 ≤ M) (ha : M ≤ A) (hL : 0 ≤ L) (hη : 0 < η) (hl0 : 0 ≤ l) (hu0 : 0 ≤ u)
    (test : ∀ f, ok f →
      let loss := probeWeight s n cartesianLength - probeWeight s n f.metric
      0 ≤ loss ∧ vZ f ≤ M + η + loss ∧ vE f ≤ A + η + loss ∧
        vG f ≤ A + η + loss ∧ vJ f ≤ L + η + loss)
    (normal : ∀ f, ok f → ∃ Q t, ProbeNormal f.cost x Q t)
    (small : ∀ f, ok f → ∃ Q t, ProbeNormal f.cost (fun i : ↥I => x i.val) Q t)
    (sel : ∀ f, ok f → f.cost ↥I (fun i => x i.val)
      (fun i => i ∈ (Set.univ : Set ↥I) → ZMod 2) (fullDiagonal Set.univ (ZMod 2)) = vJ f)
    (wire : ∀ f, ok f → ∀ i j : ↥s, i ≠ j →
        f.cost (Fin r) x (fun u => u ∈ ({idx i,idx j} : Finset (Fin r)) → ZMod 2)
          (fullDiagonal (({idx i,idx j} : Finset (Fin r)) : Set (Fin r)) (ZMod 2)) =
            f.metric i.val j.val)
    (boundary : ∀ δ : ℝ, ∀ hδ : 0 < δ,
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
          d₀ ≤ T ∧ ∀ o : Fin r → Fin R, ok (C.tile x origin o hR)) :
    ProbePlanarSamples (fun R => Sum.elim (P R) (triplePorts R s n idx))
      x origin b q ε M A L (probeWeight s n cartesianLength) η l u := by
  intro δ hδ
  obtain ⟨T,adm,hT,flux,extend⟩ := boundary δ hδ
  refine ⟨T,adm,hT,flux,?_⟩
  intro R hR N rate hpos
  exact probeReadSample (D.c R) (D.E R) (D.Z R) (D.G R) s n idx
    (tripleChoice R s n idx D.g D.injective) ok vZ vE vG vJ
    (D.split R) b q ε l u (D.error R) hq hu hl (D.den R) (D.divisible R)
    x origin hR hδ (M+η) (A+η) (L+η) T hl0 hu0 adm I (D.sites R)
    (add_nonneg hM hη.le) (add_le_add ha le_rfl) (add_nonneg hL hη.le)
    test (extend R hR) normal small sel
    (fun f h => ⟨(D.read R f h).1,(D.read R f h).2.1,(D.read R f h).2.2,wire f h⟩) hpos

end
end Q484.Tensor


