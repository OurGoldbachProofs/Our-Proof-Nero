import Q484.Spectral.WholePlane
import Q484.Tensor.ProbeImage
import Q484.Tensor.ProbeTest

namespace Q484.Spectral
open Q484.Tensor Filter Topology Real
open scoped Classical

variable {Γ : Type*} (ok : ProbeImage → Prop) (Δ : Set (ℝ × ℝ) → ℝ)
    (G : Γ → WholePlane Δ)

/-- One system represents the normalized limits of all fixed nonzero tensors. -/
def NormalizedProbeLimit : Prop :=
  ∀ f : ProbeStage (ℝ × ℝ) → ProbeImage, (∀ i, ok (f i)) →
    ∀ U : Ultrafilter (ProbeStage (ℝ × ℝ)), (U : Filter (ProbeStage (ℝ × ℝ))) ≤ atTop →
    (∀ x y, Tendsto (fun i => (f i).metric x y) (U : Filter (ProbeStage (ℝ × ℝ)))
      (𝓝 (cartesianLength x y))) →
    ∃ γ : Γ, ∀ (S : Type) [Fintype S] (p : S → ℝ × ℝ) (hp : Function.Injective p)
      (ap : 0 < Δ (Set.range p)) (D : S → Type) [∀ s, Fintype (D s)]
      (T : (∀ s, D s) → ℂ), T ≠ 0 →
      Tendsto (fun i => (f i).cost S p D T) (U : Filter (ProbeStage (ℝ × ℝ)))
        (𝓝 (Δ (Set.range p) * (log (((G γ).atSites S p hp ap).value D T) / log 2)))

theorem probeFlatLimit_of_normalized (h : NormalizedProbeLimit ok Δ G)
    (s : Finset (ℝ × ℝ)) (o : ℝ × ℝ)
    (S : Type) [Fintype S] (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (ap : 0 < Δ (Set.range p)) (D : S → Type) [∀ j, Fintype (D j)]
    (T : (∀ j, D j) → ℂ) (b : ℝ) (hb : 0 ≤ b)
    (hzero : ∀ f : ProbeImage, ok f → f.cost S p D 0 = 0)
    (hbound : ∀ γ, Δ (Set.range p) * (log (((G γ).atSites S p hp ap).value D T) / log 2) ≤ b) :
    probeFlatLimit s o cartesianLength (fun _ => ok) ProbeImage.metric
      (fun f => f.cost S p D T) b := by
  intro f hf U hU hd
  by_cases ht : T = 0
  · subst T
    refine ⟨0, ?_, hb⟩
    have he : (fun i => (f i).cost S p D 0) = fun _ => (0:ℝ) :=
      funext fun i => hzero (f i) (hf i)
    rw [he]
    exact tendsto_const_nhds
  · obtain ⟨γ,hγ⟩ := h f hf U hU hd
    exact ⟨_, hγ S p hp ap D T ht, hbound γ⟩

end Q484.Spectral
