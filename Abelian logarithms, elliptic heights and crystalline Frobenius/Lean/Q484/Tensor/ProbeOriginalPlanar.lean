import Q484.Tensor.ProbePlanarSamples
import Q484.Tensor.ProbeNetworkLaw
import Q484.Tensor.ProbeOriginalData
import Q484.Tensor.ProbeOriginalNatural
import Q484.Tensor.ProbeSelectorRange

namespace Q484.Tensor
open Q484.Spectral Real
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

theorem probeOriginalPlanar [ProbeMeshInput] {S J : Type} [Fintype S] [Nontrivial S] [Fintype J]
    {r : ℕ} (p : S → ℝ × ℝ) (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)
    (s : Finset (ℝ × ℝ)) (n : ℕ) (idx : ↥s ↪ Fin r)
    (e : S ↪ Fin r) (hxi : Function.Injective x)
    (hx : ∀ i, x (idx i) = i.val) (hp : ∀ i, x (e i) = p i)
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j)) (hs : ∀ j, (support j).Nonempty)
    (D : S → Type) [∀ i, Fintype (D i)] (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (Z G : (∀ i, D i) → ℝ) (b q : ℕ)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b) (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ))
    (ok : ProbeImage → Prop) (net : ProbeNetworkLaw ok)
    (w M B L η l u : ℝ) (hM : 0 ≤ M) (hB : M ≤ B) (hL : 0 ≤ L)
    (hη : 0 < η) (hl0 : 0 ≤ l) (hu0 : 0 ≤ u)
    (hw : (∑ j, (log (Fintype.card (A j)) / log 2) * δ (p '' support j)) = w)
    (hq : 0 < q) (hu : (b : ℝ) / (b + (q : ℝ)) < u) :
    let Y := originalIndicator support A D read
    let ε := frob (Y - Z - G) / frob Y
    0 ≤ ε → log (1+3*ε) / log 2 < l →
    (∀ f, ok f →
      let loss := probeWeight s n cartesianLength - probeWeight s n f.metric
      0 ≤ loss ∧ f.cost S p D (fun i => (Z i : ℂ)) ≤ M + η + loss ∧
        f.cost S p D (fun i => ((Y-Z-G) i : ℂ)) ≤ B + η + loss ∧
        f.cost S p D (fun i => (G i : ℂ)) ≤ B + η + loss ∧
        f.cost S p (fun i => i ∈ (Set.univ : Set S) → ZMod 2)
          (fullDiagonal Set.univ (ZMod 2)) ≤ L + η + loss) →
    Nonempty (PlanarGridData (w+3*probeWeight s n cartesianLength)
      (M+3*probeWeight s n cartesianLength+η) (B-M) (L+η) l u) := by
  intro Y ε he hl test
  let P := fun R => originalPorts R e support A ha
  letI : Nontrivial (Fin r) := e.injective.nontrivial
  letI : Nontrivial ↥(Set.range e) := (Equiv.ofInjective e e.injective).injective.nontrivial
  have hne := originalPorts_nonempty 0 e support A ha hs
  have hwt : (∑ j, (log ((P 0 j).m : ℝ) / log 2) * δ (x '' ↑(P 0 j).sites)) = w := by
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hw
    rw [show x '' ↑(P 0 j).sites = p '' support j from
      originalPorts_coordinates 0 e support A ha p x hp j]
    rfl
  refine probePlanarData P x origin s n idx (fun _ _ => rfl) (fun _ _ => rfl)
    hne hxi hx hwt rfl hq he hl hu ?_
  let g := fun i : Fin r => (i.val : ℝ)
  have hg : Function.Injective g := fun _ _ h => Fin.ext (Nat.cast_injective (R := ℝ) h)
  have norm := fun f hf => net.normal f hf (Fin r) x
  have small := fun f hf => net.normal f hf ↥(Set.range e) (fun i => x i.val)
  let data := probeOriginalData e support A ha hs D read p x g hg Z G b q hZ hG ok
    (fun R f hf V hV => by
      obtain ⟨Q,t,hn⟩ := norm f hf
      exact (probeOriginalNatural R e support A ha D read hp hn V hV).le)
  refine probePlanarSamples P x origin s n idx (Set.range e) b q ε M B L η l u ok
    _ _ _ (fun f => f.cost S p (fun i => i ∈ (Set.univ : Set S) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2))) data hq hu hl hM hB hL hη hl0 hu0
    test norm small ?_ ?_ (net.boundary P x origin s n idx hxi (fun _ _ => rfl)
      (fun _ _ => rfl) hne)
  · intro f hf
    obtain ⟨Q,t,hn⟩ := small f hf
    exact probeSelectorRange e p x hp hn
  · intro f hf i j hij
    rw [net.wire f hf x _ _ (idx.injective.ne hij),hx,hx]

end
end Q484.Tensor

