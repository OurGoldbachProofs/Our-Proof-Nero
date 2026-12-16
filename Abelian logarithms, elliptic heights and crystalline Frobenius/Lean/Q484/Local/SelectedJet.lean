import Q484.Local.GreedyJet
import Q484.Local.SelectedGrid

namespace Q484.Local
open Finset Q484.Tensor Q484.Smooth MvPolynomial NumberField IsDedekindDomain
open scoped NumberField Classical

set_option maxHeartbeats 2200000 in
theorem selectedJet {F I V : Type} [AddCommGroup I] {d J : ℕ} (D : Finset (Fin d → ℕ)) [Nonempty ↥D] (hj : ∀ k ∈ D, (∑ j, k j) ≤ J) {m₀ s₀ : ℕ} (y : ℝ) [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Nonempty I]
    (s : Finset (Ideal (𝓞 F))) (K : ↥s → Type) [∀ v, NormedField (K v)]
    [∀ v, Algebra F (K v)]
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (p : ℕ) [hpPrime : Fact p.Prime] [∀ v, NormedAlgebra ℚ_[p] (K v)] (H P : ℝ)
    (dense : ∀ v, DenseRange (algebraMap F (K v))) (fw : fullBallApproximation F)
    (prime : ↥s → HeightOneSpectrum (𝓞 F))
    (compatible : ∀ v (a : F), ‖algebraMap F (K v) a‖ ≤ 1 → (prime v).valuation F a ≤ 1)
    (Ashift : (Fin (m₀*s₀) × Bool) → ℤ → Matrix (I × ↥D) (I × ↥D) F)
    (π : Ideal (𝓞 F) → Equiv.Perm (I × ↥D))

    {Lab Fac Tor Test Coef : Type} [Fintype Lab] [DecidableEq Lab] [Nonempty Lab]
    [Fintype Fac] [DecidableEq Fac] [AddCommGroup Tor] [Fintype Tor] [DecidableEq Tor]
    [DecidableEq Test] [Fintype Coef] [DecidableEq Coef]
    {N g C : ℕ} (hN : 0 < N) (hg : 0 < g)
    (hTor : Fintype.card Tor = N ^ (2*g)) (embed : (Fac → Tor) ↪ I)
    (loci : ∀ K : Finset Lab, Fac → Finset (↥K → Tor))
    (hbad : ∀ K : Finset Lab, K.card = g+1 → ∀ j,
      (loci K j).card ≤ C * N ^ (2 * (g + (g+1)*(g-1))))
    (tests : Finset Test) (smallSets : Test → Fac → Coef → Finset Tor) (c badBound q : ℕ)
    (count : ∀ t ∈ tests, ∀ j h, (smallSets t j h).card ≤ badBound)
    (scale : Fintype.card Fac * Fintype.card Coef * badBound * q ≤ Fintype.card Tor)
    (hq : 0 < q) (hc : c ≤ Fintype.card Lab) (hcg : Fintype.card Fac * g ≤ c)
    (hi : 3 * ((Fintype.card Lab).choose (g+1) * (Fintype.card Fac * C)) < N^2)
    (hp : 3 * (Fintype.card Lab * Fintype.card Lab) < Fintype.card (Fac → Tor))
    (ht : 3 * (tests.card * (Fintype.card Lab).choose c) < q^c)
    (n B : ℕ) (hn : n^2 ≤ Fintype.card Lab)
    (Hrow : ℝ) (hh : 0 ≤ Hrow) (hb : ballThreshold F + (Fintype.card Lab) * Hrow ≤ B * Real.log 2)
    (jet : (Fin (m₀*s₀) × Bool) → ℤ → I → (Fin d → ℕ) → MvPolynomial V F)
    (b : (Lab → Fac → Tor) → FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (good : (Lab → Fac → Tor) → FinitePlace F → I → Prop)
    (good' : InfinitePlace F → I → Prop)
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
    (original : ∀ v, waveDomain m₀ s₀ y → Matrix (I × ↥D) (I × ↥D) (K v)) (x : ∀ v, V → K v)
    (M : ℝ) (hsmall : (2 : ℝ) ^ (-40 * P) ≤ ((2 : ℝ)^M)) (hH : 0 ≤ H) (hsize : ((2 : ℝ)^M) ≤ (2 : ℝ) ^ H)
    (hR : (2 : ℝ)^M * max 1 (((Fintype.card Lab).factorial : ℝ)^c * (2 : ℝ)^B) ≤ (2 : ℝ)^H) :

    let incidence := (powersetCard (g+1) (univ : Finset Lab)).biUnion
      (fun K => incidenceSamples K (productLoci (loci K)))
    (∀ f ∉ incidence, Function.Injective f → ∀ l x,
      (∃ t ∈ tests, ∀ i, ¬ good f l (x + embed (f i)) → ∃ j h, f i j ∈ smallSets t j h) ∨
      (univ.filter fun i => ¬ good f l (x + embed (f i))).card ≤ Fintype.card Fac * g) →
    (∀ w x, ∃ t ∈ tests, ∀ a : Fac → Tor, ¬ good' w (x + embed a) → ∃ j h, a j ∈ smallSets t j h) →
    (∀ f ∉ incidence, Function.Injective f →
      (∀ w, 0 ≤ b f w) ∧ (∀ r, coefficientCost r (b f) aa ≤ Hbudget) ∧
      ∀ (l : FinitePlace F) (u : waveDomain m₀ s₀ y) i, good f l i →
      ∀ k : Fin d → ℕ, (∑ j, k j) ≤ J → ∀ e,
      l ((jet u.1.1 u.1.2 i k).coeff e) ≤ (2 : ℝ) ^ b f l) →
    (∀ w, 0 ≤ aa w) →
    gridWaveConclusion y s K p H P Ashift π (Fintype.card Lab) B c degree A Hbudget original x M
      (fun U => (1 - U).rank * n ≤ 2 * c * Fintype.card (I × ↥D)) (fun q z => Q484.Arch.polyGridJet D (jet q z)) := by
  intro incidence hf harch finite haa
  obtain ⟨f,S,hfi,hinj,_,hS,hs,hc₁,hc₂⟩ :=
    selectedGrid hN hg hTor embed loci hbad tests smallSets c badBound q count scale hq hc
      hcg hi hp ht good good' hf harch
  obtain ⟨hb',hbudget,reg⟩ := finite f hfi hinj
  rw [← hs] at hn hb hcst hR ⊢
  exact greedyJet D hj y s K ultra p H P dense fw prime compatible Ashift π S hS n B c hn
    Hrow hh hb jet (b f) aa (good f) good' hc₁ hc₂ degree hrow reg ha hd A Hbudget hA hcst
    hb' haa hbudget original x M hsmall hH hsize hR

end Q484.Local
