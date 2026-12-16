import Q484.Tensor.ProbeNetworkLaw
import Q484.Spectral.ProbeGatherBound
import Q484.Spectral.CoincidentWire

namespace Q484.Perimeter

open Q484.Tensor Q484.Spectral Real
open scoped Classical

variable {S : Type} [Fintype S]

/-- Concentrating every leg at one site turns any nonzero tensor into
a tensor depending on that site alone. -/
theorem placed_constant_one (P : OrdinarySystem S) (j : S)
    {I : Type} [Fintype I] (D : I → Type) [∀ i, Fintype (D i)]
    (U : (∀ i, D i) → ℂ) (hn : U ≠ 0) :
    P.placed (fun _ : I => j) D U = 1 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  unfold OrdinarySystem.placed
  refine @OrdinarySystem.singleSite_value S _ P (incidenceBasis (fun _ : I => j) D) ?_
    (incidenceTensor (fun _ : I => j) D U) j (fun _ i => x i.val) ?_ ?_
  · exact hx
  · intro y z he
    change U (fun i => y j ⟨i,rfl⟩) = U (fun i => z j ⟨i,rfl⟩)
    rw [he]

variable {ok : ProbeImage → Prop}

/-- The placed normalization also covers constant placements of a
nonzero tensor. No condition on the cost of the zero tensor is used. -/
theorem uniform_collapse (net : ProbeNetworkLaw ok) (f : ProbeImage) (hf : ok f)
    (o : ℝ × ℝ) (D : S → Type) [∀ i, Fintype (D i)]
    (U : (∀ i, D i) → ℂ) (hn : U ≠ 0) :
    f.cost S (fun _ => o) D U = 0 := by
  obtain ⟨P,t,h⟩ := net.normal f hf Bool (fun _ => o)
  have hc := h.placed (fun _ : S => false) D U hn
  rw [placed_constant_one P false D U hn, log_one, zero_div, mul_zero] at hc
  exact hc

theorem uniform_gather [DecidableEq S] [Nontrivial S]
    (net : ProbeNetworkLaw ok) (f : ProbeImage) (hf : ok f) (p : S → ℝ × ℝ)
    (hp : Function.Injective p) (D : S → Type) [∀ i, Fintype (D i)]
    [∀ i, Nonempty (D i)] (V : (∀ i, D i) → ℝ) (hn : V ≠ 0) :
    f.cost S p D (fun i => (V i : ℂ)) ≤
      siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2) := by
  have hc : (fun i => (V i : ℂ)) ≠ 0 := by
    intro he
    apply hn
    funext i
    exact Complex.ofReal_injective (by simpa using congrFun he i)
  let j := Classical.arbitrary S
  exact probeGatherDiameter f p D _ j hc (uniform_collapse net f hf (p j) D _ hc)

end Q484.Perimeter

