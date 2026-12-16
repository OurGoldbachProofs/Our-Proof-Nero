import Q484.Spectral.ProbeActualFour
import Q484.Tensor.ProbeImageTest

namespace Q484.Tensor
open Q484.Spectral Real
open scoped Classical
noncomputable section

theorem probeEnvelopeGrid {Γ : Type*} [Nonempty Γ] {Δ : Set (ℝ × ℝ) → ℝ}
    (ok : ProbeImage → Prop) (G : Γ → WholePlane Δ) (h : ProbeImageAxioms ok G)
    (shared : ∀ γ, (G γ).diagonals)
    {S : Type} [Fintype S] (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (ap : 0 < Δ (Set.range p)) (o : ℝ × ℝ)
    (metric : ∀ γ, wireMetric ((G γ).atSites S p hp ap) p (Δ (Set.range p)))
    (D : S → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (Y Z E B : (∀ i, D i) → ℝ) (hz : Z ≠ 0)
    (gap : ordinaryEnvelope (fun γ => (G γ).atSites S p hp ap) (Δ (Set.range p)) D Z <
      ordinaryEnvelope (fun γ => (G γ).atSites S p hp ap) (Δ (Set.range p)) D Y) (η : ℝ) (hη : 0 < η) :
    let P := ordinaryEnvelope (fun γ => (G γ).atSites S p hp ap) (Δ (Set.range p)) D
    let A := P Y + siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2)
    ∃ (s : Finset (ℝ × ℝ)) (n r : ℕ) (idx : ↥s ≃ Fin r) (x : Fin r → ℝ × ℝ)
      (e : S ↪ Fin r), Function.Injective x ∧ (∀ i, x (idx i) = i.val) ∧
      (∀ i, x (e i) = p i) ∧ 0 ≤ probeWeight s n cartesianLength ∧
      ∀ f : ProbeImage, ok f →
        let loss := probeWeight s n cartesianLength - probeWeight s n f.metric
        0 ≤ loss ∧
        f.cost S p D (fun i => (Z i : ℂ)) ≤ P Z + η + loss ∧
        f.cost S p D (fun i => (E i : ℂ)) ≤ A + η + loss ∧
        f.cost S p D (fun i => (B i : ℂ)) ≤ A + η + loss ∧
        f.cost S p (fun i => i ∈ (Set.univ : Set S) → ZMod 2)
          (fullDiagonal Set.univ (ZMod 2)) ≤ Δ (Set.range p) + η + loss := by
  intro P A
  obtain ⟨hZ,hE,hB,hJ⟩ :=
    probeActualFour ok G h shared p hp ap o metric D Y Z E B hz gap
  exact imageTestGrid p hp o ok _ _ _ _ (P Z) A (Δ (Set.range p)) η hη hZ hE hB hJ

end
end Q484.Tensor
