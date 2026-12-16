import Q484.Spectral.ProbeActualTest
import Q484.Spectral.EnvelopeUpper

namespace Q484.Spectral
open Q484.Tensor Real
open scoped Classical
noncomputable section

theorem probeActualFour {Γ : Type*} [Nonempty Γ] {Δ : Set (ℝ × ℝ) → ℝ}
    (ok : ProbeImage → Prop) (G : Γ → WholePlane Δ) (h : ProbeImageAxioms ok G)
    (shared : ∀ γ, (G γ).diagonals)
    {S : Type} [Fintype S] (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (ap : 0 < Δ (Set.range p)) (o : ℝ × ℝ)
    (metric : ∀ γ, wireMetric ((G γ).atSites S p hp ap) p (Δ (Set.range p)))
    (D : S → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (Y Z E B : (∀ i, D i) → ℝ) (hz : Z ≠ 0)
    (gap : ordinaryEnvelope (fun γ => (G γ).atSites S p hp ap) (Δ (Set.range p)) D Z <
      ordinaryEnvelope (fun γ => (G γ).atSites S p hp ap) (Δ (Set.range p)) D Y) :
    let P := ordinaryEnvelope (fun γ => (G γ).atSites S p hp ap) (Δ (Set.range p)) D
    let A := P Y + siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2)
    ImageTest (Finset.univ.image p) o ok (fun f => f.cost S p D (fun i => (Z i : ℂ))) (P Z) ∧
    ImageTest (Finset.univ.image p) o ok (fun f => f.cost S p D (fun i => (E i : ℂ))) A ∧
    ImageTest (Finset.univ.image p) o ok (fun f => f.cost S p D (fun i => (B i : ℂ))) A ∧
    ImageTest (Finset.univ.image p) o ok (fun f => f.cost S p
      (fun i => i ∈ (Set.univ : Set S) → ZMod 2) (fullDiagonal Set.univ (ZMod 2)))
      (Δ (Set.range p)) := by
  intro P A
  let K := fun γ => (G γ).atSites S p hp ap
  letI : Nonempty S := (K (Classical.arbitrary Γ)).nonempty
  have hm : 0 ≤ P Z := ordinaryEnvelope_nonneg K _ ap.le D Z hz
  have hy : 0 ≤ P Y := hm.trans gap.le
  have hu := ordinaryEnvelope_upper K p _ ap.le metric D Y
  have ha : 0 ≤ A := add_nonneg hy (hy.trans hu)
  have err (V : (∀ i, D i) → ℝ) :
      ImageTest (Finset.univ.image p) o ok (fun f => f.cost S p D (fun i => (V i : ℂ))) A :=
    probeActualTest ok G h p hp ap o D _ A ha (fun γ =>
      (ordinaryCoordinate_upper K p _ ap.le metric D V γ).trans (le_add_of_nonneg_left hy))
  exact ⟨probeActualTest ok G h p hp ap o D _ _ hm
      (ordinaryCoordinate_le_envelope K p _ ap.le metric D Z),
    err E,err B,probeActualTest ok G h p hp ap o _ _ _ ap.le
      (fun γ => (probeSelectorBound G shared p hp ap γ).le)⟩

end
end Q484.Spectral
