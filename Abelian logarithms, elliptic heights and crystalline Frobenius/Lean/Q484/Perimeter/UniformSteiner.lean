import Q484.Perimeter.Uniform
import Q484.Perimeter.Steiner

namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor Real
open scoped Classical
noncomputable section

/-- Appendix B.1 with auxiliary tree vertices. The only spectral theorem
used beyond the ordinary target and its extension laws (ATG pp. 8–9, 22)
is ATG Lemma 7.1, p. 23, on the fixed terminal mesh, taking the modular
plane of Theorem 5.8 and the second error in Theorem 6.1 with D = 2. -/
theorem uniform_network_steiner {S J : Type} [Fintype S] [Fintype J]
    (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j)) (hs : ∀ j, (support j).Nontrivial)
    (D : S → Type) [∀ i, Fintype (D i)] (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (Z G : (∀ i, D i) → ℝ) (b q : ℕ)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ)) (hq : 0 < q)
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (terminal : fixedTerminalFlux targets)
    (M L : ℝ) {U : Type} [Fintype U] (e : S ↪ U) (x : U → ℝ × ℝ)
    (he : ∀ i, x (e i) = p i) (tree : TreeSpan x Set.univ L) (hM : 0 ≤ M)
    (bound : ∀ T ∈ targets, ∀ a : ℝ, 0 < a → ∀ y : S → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) →
      a * T.cost S y D (fun i => (Z i : ℂ)) ≤ M) :
    let Y := originalIndicator support A D read
    let ρ := log (1+3*(frob (Y-Z-G) / frob Y)) / log 2 + (b : ℝ) / (b + (q : ℝ))
    ρ ≤ 2/3 →
    (∑ j, (log (Fintype.card (A j)) / log 2) * δ (p '' support j)) ≤
      M + ρ * (siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2)) +
        L * patternEntropy ρ := by
  exact uniform_from_selector p hp support A ha hs D read Z G b q hZ hG hq targets ord ext
    terminal M L tree.nonneg (fun net f hf => uniform_steiner net f hf e x p he tree) hM bound

end
end Q484.Perimeter

#print axioms Q484.Perimeter.uniform_network_steiner
