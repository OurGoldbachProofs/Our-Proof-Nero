import Q484.Local.GridWaveConclusion
import Q484.Local.GreedySize
import Q484.Local.GroupedExceptions
import Q484.Local.GridBlocks

namespace Q484.Local
open Q484.Tensor Q484.Smooth MvPolynomial NumberField IsDedekindDomain
open scoped NumberField Classical

set_option maxHeartbeats 2200000 in
theorem greedyWave {F I V D : Type} [AddCommGroup I] [DecidableEq D] [Fintype D] [Nonempty D] {m₀ s₀ : ℕ} (y : ℝ) [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Nonempty I]
    (s : Finset (Ideal (𝓞 F))) (K : ↥s → Type) [∀ v, NormedField (K v)]
    [∀ v, Algebra F (K v)]
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (p : ℕ) [hp : Fact p.Prime] [∀ v, NormedAlgebra ℚ_[p] (K v)] (H P : ℝ)
    (dense : ∀ v, DenseRange (algebraMap F (K v))) (fw : fullBallApproximation F)
    (prime : ↥s → HeightOneSpectrum (𝓞 F))
    (compatible : ∀ v (a : F), ‖algebraMap F (K v) a‖ ≤ 1 → (prime v).valuation F a ≤ 1)
    (Ashift : (Fin (m₀*s₀) × Bool) → ℤ → Matrix (I × D) (I × D) F)
    (π : Ideal (𝓞 F) → Equiv.Perm (I × D))

    (S : Finset I) (hS : S.Nonempty) (n B c : ℕ) (hn : n ^ 2 ≤ S.card)
    (Hrow : ℝ) (hh : 0 ≤ Hrow) (hb : ballThreshold F + S.card * Hrow ≤ B * Real.log 2)
    (raw : (Fin (m₀*s₀) × Bool) → ℤ → Matrix (I × D) (I × D) (MvPolynomial V F))
    (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u : waveDomain m₀ s₀ y, ∃ k r d,
      (raw u.1.1 u.1.2 (i,k) (i,r)).coeff d = z) Hrow)
    (block : ∀ q z (i j : I × D), i.1 ≠ j.1 → raw q z i j = 0)
    (good : FinitePlace F → I → Prop) (good' : InfinitePlace F → I → Prop)
    (hc : ∀ l x, (S.filter fun y => ¬ good l (x+y)).card ≤ c)
    (hc' : ∀ l x, (S.filter fun y => ¬ good' l (x+y)).card ≤ c)
    (reg : ∀ (l : FinitePlace F) (u : waveDomain m₀ s₀ y) d i, good l i → ∀ k r,
      l ((raw u.1.1 u.1.2 (i,k) (i,r)).coeff d) ≤ (2 : ℝ) ^ b l)
    (reg' : ∀ (l : InfinitePlace F) (u : waveDomain m₀ s₀ y) d i, good' l i → ∀ k r,
      ‖l.embedding ((raw u.1.1 u.1.2 (i,k) (i,r)).coeff d)‖ ≤ (2 : ℝ) ^ aa l)
    (degree : ℕ) (hdeg : ∀ (u : waveDomain m₀ s₀ y) i j, (raw u.1.1 u.1.2 i j).totalDegree ≤ degree)
    (A Hbudget : ℝ) (hA : 0 ≤ A)
    (hcst : 1 + c * (((S.card : ℝ) + 1)^c * (((S.card : ℝ) + 1)^c + 1)) ≤ (2 : ℝ) ^ A)
    (hb' : ∀ w, 0 ≤ b w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ r, coefficientCost r b aa ≤ Hbudget)
    (original : ∀ v, waveDomain m₀ s₀ y → Matrix (I × D) (I × D) (K v)) (x : ∀ v, V → K v)
    (M : ℝ) (hsmall : (2 : ℝ) ^ (-40 * P) ≤ ((2 : ℝ)^M)) (hH : 0 ≤ H) (hsize : ((2 : ℝ)^M) ≤ (2 : ℝ) ^ H)
    (hR : (2 : ℝ)^M * max 1 ((S.card.factorial : ℝ)^c * (2 : ℝ)^B) ≤ (2 : ℝ)^H) :

    gridWaveConclusion y s K p H P Ashift π S.card B c degree A Hbudget original x M
      (fun U => (1 - U).rank * n ≤ 2 * c * Fintype.card (I × D)) raw := by
  obtain ⟨R, blocks, e, hr, hl, hmax, repr⟩ := greedyIndexAll S hS n
  obtain ⟨bad, hcf, hf⟩ := groupedExceptions S e repr good c hc
  obtain ⟨bad', hca, ha⟩ := groupedExceptions S e repr good' c hc'
  let restrict := fun q z => gridBlockRestrict e (raw q z)
  have eq : (fun q z => sumGrid (gridBlockIndex e D) (restrict q z)) = raw :=
    funext fun q => funext fun z => (gridBlocks e (raw q z) (block q z)).symm
  have hblock : ∀ g (u : waveDomain m₀ s₀ y) (i j : Fin (greedyWidth R blocks g) × D),
      i.1 ≠ j.1 → restrict u.1.1 u.1.2 g i j = 0 := by
    intro g u i j h
    apply block u.1.1 u.1.2 (e.symm ⟨g,i.1⟩, i.2) (e.symm ⟨g,j.1⟩, j.2)
    intro he
    have hh' : (⟨g,i.1⟩ : Σ g, Fin (greedyWidth R blocks g)) = ⟨g,j.1⟩ :=
      e.symm.injective he
    exact h (by simpa using hh')
  have step : gridWaveConclusion y s K p H P Ashift π S.card B c degree A Hbudget original x M
      (fun U => (1 - U).rank ≤ ∑ _g : ↥blocks ⊕ ↥R, c * Fintype.card D)
      (fun q z => sumGrid (gridBlockIndex e D) (restrict q z)) :=
    rawWave y s K ultra p H P dense fw prime compatible Ashift π
    (greedyWidth R blocks) S.card B c hmax bad bad' Hrow hh hcf hb (gridBlockIndex e D)
    restrict b aa (fun g i => hrow (e.symm ⟨g,i⟩)) hca hblock
    (fun g l u d i hi => reg l u d _ (hf g l i hi))
    (fun g l u d i hi => reg' l u d _ (ha g l i hi))
    degree (fun u g i j => hdeg u (e.symm ⟨g,i.1⟩,i.2) (e.symm ⟨g,j.1⟩,j.2))
    A Hbudget hA hcst hb' haa hbudget original x M hsmall hH hsize hR
  rw [eq] at step
  unfold gridWaveConclusion at step ⊢
  intro total shift σ sample htrue htaylor ho
  obtain ⟨U, rank, rest⟩ := step htrue htaylor ho
  exact ⟨U, greedy_raw_rank R blocks e S.card n hn hr hl c D (Equiv.refl _) U rank, rest⟩

end Q484.Local
