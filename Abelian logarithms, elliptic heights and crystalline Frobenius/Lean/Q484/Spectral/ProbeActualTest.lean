import Q484.Spectral.ProbeGatherBound
import Q484.Spectral.ProbeFlatSystem
import Q484.Spectral.ProbeSelectorBound
import Q484.Tensor.ProbeImageTest

namespace Q484.Spectral
open Q484.Tensor Real
open scoped Classical

structure ProbeImageAxioms {Γ : Type*} {Δ : Set (ℝ × ℝ) → ℝ}
    (ok : ProbeImage → Prop) (G : Γ → WholePlane Δ) : Prop where
  limit : NormalizedProbeLimit ok Δ G
  zero : ∀ f, ok f → ∀ (S : Type) [Fintype S] (p : S → ℝ × ℝ)
    (D : S → Type) [∀ i, Fintype (D i)], f.cost S p D 0 = 0
  collapse : ∀ f, ok f → ∀ (S : Type) [Fintype S] (o : ℝ × ℝ)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
    V ≠ 0 → f.cost S (fun _ => o) D V = 0

theorem probeActualTest {Γ : Type*} {Δ : Set (ℝ × ℝ) → ℝ}
    (ok : ProbeImage → Prop) (G : Γ → WholePlane Δ) (h : ProbeImageAxioms ok G)
    {S : Type} [Fintype S] (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (ap : 0 < Δ (Set.range p)) (o : ℝ × ℝ)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) (b : ℝ) (hb : 0 ≤ b)
    (bound : ∀ γ, Δ (Set.range p) * (log (((G γ).atSites S p hp ap).value D V) / log 2) ≤ b) :
    ImageTest (Finset.univ.image p) o ok (fun f => f.cost S p D V) b := by
  refine ⟨⟨∑ i, cartesianLength o (p i) * (log (Fintype.card (D i)) / log 2), ?_⟩,
    probeFlatLimit_of_normalized ok Δ G h.limit _ o S p hp ap D V b hb
      (fun f hf => h.zero f hf S p D) bound⟩
  exact fun f hf => probeGatherBoundAll f p D V o (h.zero f hf S p D)
    (h.collapse f hf S o D V)

end Q484.Spectral
