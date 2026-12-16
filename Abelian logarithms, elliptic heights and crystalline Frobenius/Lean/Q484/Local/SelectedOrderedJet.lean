import Q484.Local.SelectedJet
import Q484.Division.ReceivingGrid

namespace Q484.Local
open Q484.Division Q484.Readout Finset Q484.Tensor Q484.Smooth MvPolynomial NumberField IsDedekindDomain
open scoped NumberField Classical Fin.CommRing

set_option maxHeartbeats 2200000 in
theorem selectedOrderedJet {F W V : Type} [Fintype W] [DecidableEq W] {N gridCount : ℕ} [NeZero N] {d J : ℕ} (D : Finset (Fin d → ℕ)) [Nonempty ↥D] (hj : ∀ k ∈ D, (∑ j, k j) ≤ J) {m₀ s₀ : ℕ} (y : ℝ) [Field F] [NumberField F]
    [DecidableEq (Fin gridCount → FullGrid W N)]
    (s : Finset (Ideal (𝓞 F))) (K : ↥s → Type) [∀ v, NormedField (K v)]
    [∀ v, Algebra F (K v)]
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (p : ℕ) [hpPrime : Fact p.Prime] [∀ v, NormedAlgebra ℚ_[p] (K v)] (H P : ℝ)
    (dense : ∀ v, DenseRange (algebraMap F (K v))) (fw : fullBallApproximation F)
    (prime : ↥s → HeightOneSpectrum (𝓞 F))
    (compatible : ∀ v (a : F), ‖algebraMap F (K v) a‖ ≤ 1 → (prime v).valuation F a ≤ 1)
    (Ashift : (Fin (m₀*s₀) × Bool) → ℤ → Matrix ((Fin gridCount → FullGrid W N) × ↥D) ((Fin gridCount → FullGrid W N) × ↥D) F)
    (π : Ideal (𝓞 F) → Equiv.Perm ((Fin gridCount → FullGrid W N) × ↥D))

    {Lab Test Coef : Type} [Fintype Lab] [DecidableEq Lab] [Nonempty Lab]
    [DecidableEq Test] [Fintype Coef] [DecidableEq Coef]
    {g C : ℕ} (hN : 0 < N) (hg : 0 < g)
    (hdim : Fintype.card W = 2*g)
    (loci : ∀ K : Finset Lab, (Fin gridCount × Option W) → Finset (↥K → (W → ZMod N)))
    (hbad : ∀ K : Finset Lab, K.card = g+1 → ∀ j,
      (loci K j).card ≤ C * N ^ (2 * (g + (g+1)*(g-1))))
    (tests : Finset Test) (smallSets : Test → (Fin gridCount × Option W) → Coef → Finset (W → ZMod N)) (c badBound q : ℕ)
    (count : ∀ t ∈ tests, ∀ j h, (smallSets t j h).card ≤ badBound)
    (scale : Fintype.card (Fin gridCount × Option W) * Fintype.card Coef * badBound * q ≤ Fintype.card (W → ZMod N))
    (hq : 0 < q) (hc : c ≤ Fintype.card Lab) (hcg : Fintype.card (Fin gridCount × Option W) * g ≤ c)
    (hi : 3 * ((Fintype.card Lab).choose (g+1) * (Fintype.card (Fin gridCount × Option W) * C)) < N^2)
    (hp : 3 * (Fintype.card Lab * Fintype.card Lab) < Fintype.card ((Fin gridCount × Option W) → (W → ZMod N)))
    (ht : 3 * (tests.card * (Fintype.card Lab).choose c) < q^c)
    (n B : ℕ) (hn : n^2 ≤ Fintype.card Lab)
    (Hrow : ℝ) (hh : 0 ≤ Hrow) (hb : ballThreshold F + (Fintype.card Lab) * Hrow ≤ B * Real.log 2)
    (jet : (Fin (m₀*s₀) × Bool) → ℤ → (Fin gridCount → FullGrid W N) → (Fin d → ℕ) → MvPolynomial V F)
    (b : (Lab → (Fin gridCount × Option W) → (W → ZMod N)) → FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (good : (Lab → (Fin gridCount × Option W) → (W → ZMod N)) → FinitePlace F → (Fin gridCount → FullGrid W N) → Prop)
    (good' : InfinitePlace F → (Fin gridCount → FullGrid W N) → Prop)
    (degree : ℕ)
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u : waveDomain m₀ s₀ y,
      ∃ k : Fin d → ℕ, (∑ j, k j) ≤ J ∧ ∃ e, (jet u.1.1 u.1.2 i k).coeff e = z) Hrow)
    (ha : ∀ (l : InfinitePlace F) (u : waveDomain m₀ s₀ y) i, good' l i →
      ∀ k : Fin d → ℕ, (∑ j, k j) ≤ J → ∀ e,
      ‖l.embedding ((jet u.1.1 u.1.2 i k).coeff e)‖ ≤ (2 : ℝ) ^ aa l)
    (hd : ∀ (u : waveDomain m₀ s₀ y) i (k : Fin d → ℕ), (∑ j, k j) ≤ J →
      (jet u.1.1 u.1.2 i k).totalDegree ≤ degree)
    (A Hbudget : ℝ) (hA : 0 ≤ A)
    (hcst : 1 + c * ((((Fintype.card Lab) : ℝ) + 1)^c * ((((Fintype.card Lab) : ℝ) + 1)^c + 1)) ≤ (2 : ℝ) ^ A)
    (original : ∀ v, waveDomain m₀ s₀ y → Matrix ((Fin gridCount → FullGrid W N) × ↥D) ((Fin gridCount → FullGrid W N) × ↥D) (K v)) (x : ∀ v, V → K v)
    (M : ℝ) (hsmall : (2 : ℝ) ^ (-40 * P) ≤ ((2 : ℝ)^M)) (hH : 0 ≤ H) (hsize : ((2 : ℝ)^M) ≤ (2 : ℝ) ^ H)
    (hR : (2 : ℝ)^M * max 1 (((Fintype.card Lab).factorial : ℝ)^c * (2 : ℝ)^B) ≤ (2 : ℝ)^H) :

    let incidence := (powersetCard (g+1) (univ : Finset Lab)).biUnion
      (fun K => incidenceSamples K (productLoci (loci K)))
    (∀ f ∉ incidence, Function.Injective f → ∀ l x,
      (∃ t ∈ tests, ∀ i, ¬ good f l (x + orderedTorsionEmbed W N gridCount (f i)) → ∃ j h, f i j ∈ smallSets t j h) ∨
      (univ.filter fun i => ¬ good f l (x + orderedTorsionEmbed W N gridCount (f i))).card ≤ Fintype.card (Fin gridCount × Option W) * g) →
    (∀ w x, ∃ t ∈ tests, ∀ a : (Fin gridCount × Option W) → (W → ZMod N), ¬ good' w (x + orderedTorsionEmbed W N gridCount a) → ∃ j h, a j ∈ smallSets t j h) →
    (∀ f ∉ incidence, Function.Injective f →
      (∀ w, 0 ≤ b f w) ∧ (∀ r, coefficientCost r (b f) aa ≤ Hbudget) ∧
      ∀ (l : FinitePlace F) (u : waveDomain m₀ s₀ y) i, good f l i →
      ∀ k : Fin d → ℕ, (∑ j, k j) ≤ J → ∀ e,
      l ((jet u.1.1 u.1.2 i k).coeff e) ≤ (2 : ℝ) ^ b f l) →
    (∀ w, 0 ≤ aa w) →
    gridWaveConclusion y s K p H P Ashift π (Fintype.card Lab) B c degree A Hbudget original x M
      (fun U => (1 - U).rank * n ≤ 2 * c * Fintype.card ((Fin gridCount → FullGrid W N) × ↥D)) (fun q z => Q484.Arch.polyGridJet D (jet q z)) := by
  have htors : Fintype.card (W → ZMod N) = N ^ (2*g) := by
    rw [Fintype.card_fun, ZMod.card, hdim]
  intro incidence hf ha' hfin haa
  have step := selectedJet D hj y s K ultra p H P dense fw prime compatible Ashift π
    hN hg htors (orderedTorsionEmbed W N gridCount) loci hbad tests smallSets c badBound q count scale
    hq hc hcg hi hp ht n B hn Hrow hh hb jet b aa good good' degree hrow ha hd
    A Hbudget hA hcst original x M hsmall hH hsize hR
  exact step hf ha' hfin haa

end Q484.Local
