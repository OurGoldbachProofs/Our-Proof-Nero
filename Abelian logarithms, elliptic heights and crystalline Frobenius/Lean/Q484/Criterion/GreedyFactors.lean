import Q484.Local.GreedyWave

namespace Q484.Criterion
open Q484.Local Q484.Tensor MvPolynomial NumberField IsDedekindDomain
open scoped NumberField Classical

set_option maxHeartbeats 3200000 in
theorem greedyFactors {F I V D Ξ W : Type} [AddCommGroup I] [DecidableEq D] [Fintype D]
    [Nonempty D] [Field F] [NumberField F] [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype Ξ] (fw : fullBallApproximation F)
    (K : W → Type) [∀ w, NormedField (K w)] [∀ w, Algebra F (K w)]
    (prime : W → HeightOneSpectrum (𝓞 F))
    (compatible : ∀ w (x : F), ‖algebraMap F (K w) x‖ ≤ 1 → (prime w).valuation F x ≤ 1)
    (ultra : ∀ w (x y : K w), ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (p : ℕ) [Fact p.Prime] [∀ w, NormedAlgebra ℚ_[p] (K w)]
    (S : Finset I) (hS : S.Nonempty) (n B c : ℕ) (hn : n ^ 2 ≤ S.card)
    (Hrow : ℝ) (hh : 0 ≤ Hrow) (hb : ballThreshold F + S.card * Hrow ≤ B * Real.log 2)
    (raw : Ξ → Matrix (I × D) (I × D) (MvPolynomial V F))
    (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u k r d,
      (raw u (i,k) (i,r)).coeff d = z) Hrow)
    (block : ∀ u (i j : I × D), i.1 ≠ j.1 → raw u i j = 0)
    (good : FinitePlace F → I → Prop) (good' : InfinitePlace F → I → Prop)
    (hc : ∀ l x, (S.filter fun y => ¬ good l (x+y)).card ≤ c)
    (hc' : ∀ l x, (S.filter fun y => ¬ good' l (x+y)).card ≤ c)
    (reg : ∀ (l : FinitePlace F) u d i, good l i → ∀ k r,
      l ((raw u (i,k) (i,r)).coeff d) ≤ (2 : ℝ) ^ b l)
    (reg' : ∀ (l : InfinitePlace F) u d i, good' l i → ∀ k r,
      ‖l.embedding ((raw u (i,k) (i,r)).coeff d)‖ ≤ (2 : ℝ) ^ aa l)
    (hb' : ∀ w, 0 ≤ b w) :
    ∃ U : Matrix (I × D) (I × D) F, (1 - U).rank * n ≤ 2 * c * Fintype.card (I × D) ∧
      (∀ w i j, ‖algebraMap F (K w) (U i j)‖ ≤
        max 1 ((S.card.factorial : ℝ)^c * (2 : ℝ)^B)) ∧
      (∀ (l : FinitePlace F) u i j (d : V →₀ ℕ),
        l (((raw u).map (fun q => q.coeff d) * U) i j) ≤
          max (l ((2 : F) ^ B))⁻¹ ((2 : ℝ) ^ b l * (l ((S.card.factorial : F) ^ c))⁻¹)) ∧
      (∀ (l : InfinitePlace F) u i j (d : V →₀ ℕ),
        ‖l.embedding (((raw u).map (fun q => q.coeff d) * U) i j)‖ ≤
          (2 : ℝ) ^ aa l + c * (((S.card : ℝ) + 1)^c *
            ((2 : ℝ) ^ aa l * ((S.card : ℝ) + 1)^c + 1))) := by
  obtain ⟨R, blocks, e, hr, hl, hmax, repr⟩ := greedyIndexAll S hS n
  obtain ⟨bad, hcf, hf⟩ := groupedExceptions S e repr good c hc
  obtain ⟨bad', hca, ha⟩ := groupedExceptions S e repr good' c hc'
  let restrict := fun u => gridBlockRestrict e (raw u)
  have eq (u : Ξ) : sumGrid (gridBlockIndex e D) (restrict u) = raw u :=
    (gridBlocks e (raw u) (block u)).symm
  have hblock : ∀ g u (i j : Fin (greedyWidth R blocks g) × D),
      i.1 ≠ j.1 → restrict u g i j = 0 := by
    intro g u i j h
    apply block u (e.symm ⟨g,i.1⟩, i.2) (e.symm ⟨g,j.1⟩, j.2)
    intro he
    have hh' : (⟨g,i.1⟩ : Σ g, Fin (greedyWidth R blocks g)) = ⟨g,j.1⟩ :=
      e.symm.injective he
    exact h (by simpa using hh')
  let arr := fun g (u : Ξ) => restrict u g
  choose r badf hcard hs htwo hone hreg using
    (fun g => waveSupport (arr g) B c b hb' (bad g) (hcf g)
      (fun l u d i hi => reg l u d _ (hf g l i hi)))
  obtain ⟨hu, hlag⟩ := group_arch_bounds (greedyWidth R blocks) S.card c hmax bad' hca
  obtain ⟨U, rank, hU, hfin, hinf⟩ := groupedCorrection fw K prime compatible ultra
    (greedyWidth R blocks) S.card B c hmax r badf bad'
    (fun g => waveMf (arr g)) (fun g => waveMa (arr g))
    (fun g => waveF (arr g)) (fun g => waveA (arr g)) Hrow
    ((S.card.factorial : ℝ)^c * (2 : ℝ)^B) hh hcard hs htwo hone
    (fun g l _ => rowMf_value (waveSamples (arr g)) l)
    (fun g l => rowMaximum_one (waveSamples (arr g)) l)
    (fun g l => zero_lt_one.trans_le (rowMaximum_one (waveSamples (arr g)) l))
    (fun g l _ => wave_hf (arr g) l) (fun g => wave_ha (arr g))
    (fun g i => waveRowCost (arr g) i Hrow (hrow (e.symm ⟨g,i⟩)) (r g)) hb
    (groupDenominator (F := F) K p S.card c B) (by positivity)
    (gridBlockIndex e D) restrict b aa (((S.card : ℝ) + 1)^c) (((S.card : ℝ) + 1)^c)
    (by positivity) (by positivity) hca hu hlag hblock
    (fun g => wave_full_f (arr g)) hreg (fun g => wave_full_a (arr g))
    (fun g l u d i hi => reg' l u d _ (ha g l i hi))
  simp only [eq] at hfin hinf
  exact ⟨U, greedy_raw_rank R blocks e S.card n hn hr hl c D (Equiv.refl _) U rank,
    hU, hfin, hinf⟩

end Q484.Criterion
