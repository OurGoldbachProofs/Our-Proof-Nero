import Q484.Tensor.ProbePlanarOfData

namespace Q484.Tensor
open Q484.Spectral Filter Topology
noncomputable section

/-- Restrict any ordinary spectral target to an isometric Euclidean plane. -/
theorem probePlaneSeed (T : ImageTarget) (ord : T.ordinary) (p : ℝ × ℝ → T.Y)
    (hp : ∀ x y, T.dist (p x) (p y) = cartesianLength x y) :
    ∃ cost, (probeEuclideanTarget cost).ordinary := by
  let U : Ultrafilter Unit := pure ()
  refine ⟨_, probeLimitOrdinary (fun _ : Unit => T) (fun _ => 1) (fun _ => p) U
    (fun _ => zero_lt_one) (fun _ x y => ?_) (fun _ => ord) (fun x y => ?_)⟩
  · simpa only [one_mul] using (hp x y).le
  · simp only [one_mul, hp]
    exact tendsto_const_nhds

def probePlanarFromEmbedding (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (law : ProbeFlatLaw)
    (flux : fixedTerminalFlux targets) (T : ImageTarget) (ord : T.ordinary)
    (p : ℝ × ℝ → T.Y) (hp : ∀ x y, T.dist (p x) (p y) = cartesianLength x y) :
    PlanarInput (FlatCost (finiteHullExtension δ)) :=
  probePlanarOfData targets data ext law flux (probePlaneSeed T ord p hp)

end
end Q484.Tensor
