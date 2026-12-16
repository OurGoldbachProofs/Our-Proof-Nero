import Q484.Local.GroupRankBinary
import Q484.Local.GroupRankZero

namespace Q484.Local
open NumberField

variable {F G D S : Type} [Field F] [NumberField F] [Fintype G] [Fintype D]
  {t : G → ℕ}

private theorem groupRank_nonneg {n c : ℕ} (s : Finset (Fin n)) (hs : s.card ≤ c)
    (hn : c < n) {b : ℝ} (h : ∀ i, i ∉ s → 1 ≤ (2 : ℝ)^b) : 0 ≤ b := by
  by_contra! hneg
  have hfull : s = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    by_contra hi
    exact (not_le.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      hneg)) (h i hi)
  rw [hfull,Finset.card_univ,Fintype.card_fin] at hs
  exact (not_le.mpr hn) hs

set_option maxHeartbeats 2400000 in
theorem groupRankSigned {I : Type} [DecidableEq G] [Fintype I] [DecidableEq I]
    [DecidableEq D] (fw : fullBallApproximation F)
    (T c : ℕ) (hT : 1 ≤ T) (ht : ∀ g, t g ≤ T)
    (idx : I ≃ Σ g, Fin (t g) × D)
    (raw : S → ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) F)
    (block : ∀ g u (i j : Fin (t g) × D), i.1 ≠ j.1 → raw u g i j = 0)
    (H : ℝ) (hh : 0 ≤ H)
    (hrow : ∀ g i, groupRowBits (F := F)
      (fun z => ∃ u k r, raw u g (i,k) (i,r) = z) H)
    (b : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ)
    (bad : ∀ g, FinitePlace F → Finset (Fin (t g)))
    (bad' : ∀ g, InfinitePlace F → Finset (Fin (t g)))
    (hc : ∀ g l, (bad g l).card ≤ c) (hc' : ∀ g l, (bad' g l).card ≤ c)
    (reg : ∀ g (l : FinitePlace F) u i, i ∉ bad g l → ∀ k r,
      max 1 (l (raw u g (i,k) (i,r))) ≤ (2 : ℝ) ^ b l)
    (reg' : ∀ g (l : InfinitePlace F) u i, i ∉ bad' g l → ∀ k r,
      max 1 ‖l.embedding (raw u g (i,k) (i,r))‖ ≤ (2 : ℝ) ^ a l) :
    ∃ C : ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) F,
      (∀ g, (1 - C g).rank ≤ c * Fintype.card D) ∧
      (1 - sumGrid idx C).rank ≤ (∑ _g : G, c * Fintype.card D) ∧
      (∀ (l : FinitePlace F) (u : S) i j,
        l ((sumGrid idx (raw u) * sumGrid idx C) i j) ≤
          max (l ((2 : F) ^ (⌈(T : ℝ) * H + Real.logb 2 ((Module.finrank ℚ F : ℝ) * Q484.Division.rootDiscr F)⌉₊ + 1)))⁻¹
            ((2 : ℝ) ^ b l * (l ((T.factorial : F) ^ c))⁻¹)) ∧
      (∀ (l : InfinitePlace F) (u : S) i j,
        ‖l.embedding ((sumGrid idx (raw u) * sumGrid idx C) i j)‖ ≤
          (2 : ℝ) ^ a l * (2 * (T : ℝ)) ^ (3*c+2)) := by
  by_cases hsmall : ∀ g, t g ≤ c
  · obtain ⟨C,hr,htot,hz⟩ := groupRankZero (F := F) idx c hsmall
    refine ⟨C,hr,htot,?_,?_⟩
    · intro l u i j
      rw [hz, mul_zero, Matrix.zero_apply, map_zero]
      exact le_max_of_le_left (inv_nonneg.mpr (NonnegHomClass.apply_nonneg l _))
    · intro l u i j
      rw [hz, mul_zero, Matrix.zero_apply, map_zero, norm_zero]
      positivity
  push Not at hsmall
  obtain ⟨g,hg⟩ := hsmall
  have hfin (u : S) (j : I) (l : FinitePlace F) : 0 ≤ b l := by
    let k := (idx j).2.2
    exact groupRank_nonneg _ (hc g l) hg (fun i hi =>
      (le_max_left _ _).trans (reg g l u i hi k k))
  have hinf (u : S) (j : I) (l : InfinitePlace F) : 0 ≤ a l := by
    let k := (idx j).2.2
    exact groupRank_nonneg _ (hc' g l) hg (fun i hi =>
      (le_max_left _ _).trans (reg' g l u i hi k k))
  obtain ⟨C,hr,htot,hf,hi⟩ := groupRankBinary fw T c hT ht idx raw block H hh hrow
    (fun l => max 0 (b l)) (fun l => max 0 (a l)) (fun _ => le_max_left _ _)
    (fun _ => le_max_left _ _) bad bad' hc hc'
    (fun g l u i hi k r => ((le_max_right _ _).trans (reg g l u i hi k r)).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_right _ _)))
    (fun g l u i hi k r => ((le_max_right _ _).trans (reg' g l u i hi k r)).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_right _ _)))
  refine ⟨C,hr,htot,?_,?_⟩
  · intro l u i j
    simpa only [max_eq_right (hfin u i l)] using hf l u i j
  · intro l u i j
    simpa only [max_eq_right (hinf u i l)] using hi l u i j

end Q484.Local
