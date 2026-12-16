import Q484.Local.GreedyWave
import Q484.Local.WaveJet

namespace Q484.Local
open Q484.Tensor Q484.Smooth MvPolynomial NumberField IsDedekindDomain
open scoped NumberField Classical

set_option maxHeartbeats 2200000 in
theorem greedyJet {F I V : Type} [AddCommGroup I] {d J : ℕ} (D : Finset (Fin d → ℕ)) [Nonempty ↥D] (hj : ∀ k ∈ D, (∑ j, k j) ≤ J) {m₀ s₀ : ℕ} (y : ℝ) [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Nonempty I]
    (s : Finset (Ideal (𝓞 F))) (K : ↥s → Type) [∀ v, NormedField (K v)]
    [∀ v, Algebra F (K v)]
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (p : ℕ) [hp : Fact p.Prime] [∀ v, NormedAlgebra ℚ_[p] (K v)] (H P : ℝ)
    (dense : ∀ v, DenseRange (algebraMap F (K v))) (fw : fullBallApproximation F)
    (prime : ↥s → HeightOneSpectrum (𝓞 F))
    (compatible : ∀ v (a : F), ‖algebraMap F (K v) a‖ ≤ 1 → (prime v).valuation F a ≤ 1)
    (Ashift : (Fin (m₀*s₀) × Bool) → ℤ → Matrix (I × ↥D) (I × ↥D) F)
    (π : Ideal (𝓞 F) → Equiv.Perm (I × ↥D))

    (S : Finset I) (hS : S.Nonempty) (n B c : ℕ) (hn : n ^ 2 ≤ S.card)
    (Hrow : ℝ) (hh : 0 ≤ Hrow) (hb : ballThreshold F + S.card * Hrow ≤ B * Real.log 2)
    (jet : (Fin (m₀*s₀) × Bool) → ℤ → I → (Fin d → ℕ) → MvPolynomial V F)
    (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (good : FinitePlace F → I → Prop) (good' : InfinitePlace F → I → Prop)
    (hc : ∀ l x, (S.filter fun y => ¬ good l (x+y)).card ≤ c)
    (hc' : ∀ l x, (S.filter fun y => ¬ good' l (x+y)).card ≤ c)
    (degree : ℕ)
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u : waveDomain m₀ s₀ y,
      ∃ k : Fin d → ℕ, (∑ j, k j) ≤ J ∧ ∃ e, (jet u.1.1 u.1.2 i k).coeff e = z) Hrow)
    (hf : ∀ (l : FinitePlace F) (u : waveDomain m₀ s₀ y) i, good l i →
      ∀ k : Fin d → ℕ, (∑ j, k j) ≤ J → ∀ e,
      l ((jet u.1.1 u.1.2 i k).coeff e) ≤ (2 : ℝ) ^ b l)
    (ha : ∀ (l : InfinitePlace F) (u : waveDomain m₀ s₀ y) i, good' l i →
      ∀ k : Fin d → ℕ, (∑ j, k j) ≤ J → ∀ e,
      ‖l.embedding ((jet u.1.1 u.1.2 i k).coeff e)‖ ≤ (2 : ℝ) ^ aa l)
    (hd : ∀ (u : waveDomain m₀ s₀ y) i (k : Fin d → ℕ), (∑ j, k j) ≤ J →
      (jet u.1.1 u.1.2 i k).totalDegree ≤ degree)
    (A Hbudget : ℝ) (hA : 0 ≤ A)
    (hcst : 1 + c * (((S.card : ℝ) + 1)^c * (((S.card : ℝ) + 1)^c + 1)) ≤ (2 : ℝ) ^ A)
    (hb' : ∀ w, 0 ≤ b w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ r, coefficientCost r b aa ≤ Hbudget)
    (original : ∀ v, waveDomain m₀ s₀ y → Matrix (I × ↥D) (I × ↥D) (K v)) (x : ∀ v, V → K v)
    (M : ℝ) (hsmall : (2 : ℝ) ^ (-40 * P) ≤ ((2 : ℝ)^M)) (hH : 0 ≤ H) (hsize : ((2 : ℝ)^M) ≤ (2 : ℝ) ^ H)
    (hR : (2 : ℝ)^M * max 1 ((S.card.factorial : ℝ)^c * (2 : ℝ)^B) ≤ (2 : ℝ)^H) :

    gridWaveConclusion y s K p H P Ashift π S.card B c degree A Hbudget original x M
      (fun U => (1 - U).rank * n ≤ 2 * c * Fintype.card (I × ↥D)) (fun q z => Q484.Arch.polyGridJet D (jet q z)) := by
  obtain ⟨hr,block,reg,reg',hdeg⟩ := waveJet y D hj jet Hrow b aa good good' degree hrow hf ha hd
  exact greedyWave y s K ultra p H P dense fw prime compatible Ashift π S hS n B c hn
    Hrow hh hb (fun q z => Q484.Arch.polyGridJet D (jet q z)) b aa hr block good good'
    hc hc' reg reg' degree hdeg A Hbudget hA hcst hb' haa hbudget original x M hsmall hH hsize hR

end Q484.Local
