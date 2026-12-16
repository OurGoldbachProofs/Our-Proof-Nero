import Q484.Local.GroupRankBudget
import Q484.Local.GroupRankInterpolation
import Q484.Local.GroupArch
import Q484.Local.WaveSupport

namespace Q484.Local
open MvPolynomial NumberField

/- Common right correction, lines 927–940. The row height uses nats.
The bit budget converts before rounding. The external input is Fan–Wan 5.2. -/
set_option maxHeartbeats 2400000 in
theorem groupRankPaper {F G I D S V : Type} [Field F] [NumberField F]
    [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype S] (fw : fullBallApproximation F)
    (t : G → ℕ) (T c : ℕ) (hT : 1 ≤ T) (ht : ∀ g, t g ≤ T)
    (idx : I ≃ Σ g, Fin (t g) × D)
    (raw : S → ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) (MvPolynomial V F))
    (block : ∀ g u (i j : Fin (t g) × D), i.1 ≠ j.1 → raw u g i j = 0)
    (H : ℝ) (hh : 0 ≤ H)
    (hrow : ∀ g i, jointEnvelope (K := F)
      (fun z => ∃ u k r d, (raw u g (i,k) (i,r)).coeff d = z) H)
    (b : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ)
    (hb : ∀ l, 0 ≤ b l) (ha : ∀ l, 0 ≤ a l)
    (bad : ∀ g, FinitePlace F → Finset (Fin (t g)))
    (bad' : ∀ g, InfinitePlace F → Finset (Fin (t g)))
    (hc : ∀ g l, (bad g l).card ≤ c) (hc' : ∀ g l, (bad' g l).card ≤ c)
    (reg : ∀ g (l : FinitePlace F) u d i, i ∉ bad g l → ∀ k r,
      l ((raw u g (i,k) (i,r)).coeff d) ≤ (2 : ℝ) ^ b l)
    (reg' : ∀ g (l : InfinitePlace F) u d i, i ∉ bad' g l → ∀ k r,
      ‖l.embedding ((raw u g (i,k) (i,r)).coeff d)‖ ≤ (2 : ℝ) ^ a l) :
    ∃ C : ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) F,
      (∀ g, (1 - C g).rank ≤ c * Fintype.card D) ∧
      (1 - sumGrid idx C).rank ≤ (∑ _g : G, c * Fintype.card D) ∧
      (∀ (l : FinitePlace F) (u : S) i j (d : V →₀ ℕ),
        l (((sumGrid idx (raw u)).map (fun q => q.coeff d) * sumGrid idx C) i j) ≤
          max (l ((2 : F) ^ groupRankBits F T H))⁻¹
            ((2 : ℝ) ^ b l * (l ((T.factorial : F) ^ c))⁻¹)) ∧
      (∀ (l : InfinitePlace F) (u : S) i j (d : V →₀ ℕ),
        ‖l.embedding (((sumGrid idx (raw u)).map (fun q => q.coeff d) * sumGrid idx C) i j)‖ ≤
          (2 : ℝ) ^ a l * (2 * (T : ℝ)) ^ (3*c+2)) := by
  classical
  let B := groupRankBits F T H
  let arr := fun g (u : S) => raw u g
  choose r badf hcf hs htwo hone hreg using
    (fun g => waveSupport (arr g) B c b hb (bad g) (hc g) (reg g))
  have hmf (g : G) (l : FinitePlace F) : 0 < waveMf (arr g) l :=
    zero_lt_one.trans_le (rowMaximum_one (waveSamples (arr g)) l)
  have hma (g : G) (l : InfinitePlace F) : 0 < waveMa (arr g) l :=
    zero_lt_one.trans_le (rowMaximum_one (waveSamples (arr g)) l)
  have chooseOne (g : G) := commonApproximant fw (r g) (badf g) (bad' g)
    (waveMf (arr g)) (waveMa (arr g)) B c (hs g)
    (fun l hl => by rw [htwo g l hl, hone g l hl, inv_one, div_one])
    (fun l _ => rowMf_value (waveSamples (arr g)) l) (hma g)
    (markedRadiusBudget (r g) (waveMf (arr g)) (waveMa (arr g)) B (t g * H)
      (hmf g) (htwo g)
      (markedRowCost (r g) (waveF (arr g)) (waveA (arr g))
        (waveMf (arr g)) (waveMa (arr g)) H (fun l _ => wave_hf (arr g) l)
        (wave_ha (arr g)) (fun i => waveRowCost (arr g) i H (hrow g i) (r g)))
      ((add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ht g)) hh) _).trans
        (groupRankBudget F T H)))
  choose U hv hv' using chooseOne
  obtain ⟨hu,hl⟩ := group_arch_bounds t T c ht bad' hc'
  have hx : 0 ≤ ((T : ℝ)+1)^c := by positivity
  obtain ⟨hf,hi⟩ := grouped_height idx U raw B T b a _ _ hx hx ht badf bad'
    (fun g => waveMf (arr g)) (fun g => waveMa (arr g)) hmf hma hcf hc' hu hl hv hv'
    block (fun g => wave_full_f (arr g)) hreg (fun g => wave_full_a (arr g)) reg'
  refine ⟨fun g => reindexedCorrection (Equiv.refl _) (U g),
    fun g => reindexedCorrection_rank (Equiv.refl _) (U g), group_correction_rank idx U,
    hf, ?_⟩
  intro l u i j d
  exact (hi l u i j d).trans (groupRank_arch_simplify T c (a l) hT (ha l))

end Q484.Local

