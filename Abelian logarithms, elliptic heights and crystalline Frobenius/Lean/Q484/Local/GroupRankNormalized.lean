import Q484.Local.GroupRankSigned
import Q484.Local.GroupRankNorm

namespace Q484.Local
open NumberField
open scoped NumberField

variable {F G D S : Type} [Field F] [NumberField F] [Fintype G] [Fintype D]
  {t : G → ℕ}

/-- Local degree ef above the rational prime. -/
noncomputable def groupRankDegree (l : FinitePlace F) : ℝ :=
  ((l.maximalIdeal.asIdeal.ramificationIdx (𝓞 ℚ) *
    l.maximalIdeal.asIdeal.inertiaDeg (𝓞 ℚ) : ℕ) : ℝ)

theorem groupRankDegree_pos (l : FinitePlace F) : 0 < groupRankDegree l := by
  unfold groupRankDegree
  exact_mod_cast mul_pos (l.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 ℚ))
    (l.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 ℚ))

/-- The finite absolute value in line 275, obtained by taking the ef-th
root of the ideal-norm absolute value. -/
noncomputable def groupRankAbs (l : FinitePlace F) (x : F) :=
  (l x) ^ (groupRankDegree l)⁻¹

def groupRankHeight (P : F → Prop) (H : ℝ) : Prop :=
  ∃ (f : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ),
    (∀ v, 0 ≤ f v) ∧ (∀ v, 0 ≤ a v) ∧
    (∀ (v : FinitePlace F) x, P x → groupRankAbs v x ≤ (2 : ℝ) ^ f v) ∧
    (∀ (v : InfinitePlace F) x, P x → ‖v.embedding x‖ ≤ (2 : ℝ) ^ a v) ∧
    ∀ s : Finset (FinitePlace F),
      (∑ v ∈ s, groupRankDegree v / Module.finrank ℚ F * f v) +
        (∑ v : InfinitePlace F, (v.mult : ℝ) / Module.finrank ℚ F * a v) ≤ H

theorem groupRankHeight.bits {P : F → Prop} {H : ℝ} (h : groupRankHeight P H) :
    groupRowBits P H := by
  obtain ⟨f,a,hf,ha,hfin,hinf,hcost⟩ := h
  refine ⟨fun v => f v * groupRankDegree v,a,
    fun v => mul_nonneg (hf v) (groupRankDegree_pos v).le, ha,
    fun v x hx => (groupRankNorm_single v _ (groupRankDegree_pos v) x _).mp
      (hfin v x hx), hinf, ?_⟩
  intro s
  refine le_trans ?_ (hcost s)
  unfold coefficientCost
  apply add_le_add_left
  exact Finset.sum_le_sum (fun v _ => le_of_eq (by ring))

set_option maxHeartbeats 2400000 in
theorem commonRightCorrection {I : Type} [DecidableEq G] [Fintype I] [DecidableEq I]
    [DecidableEq D] (fw : fullBallApproximation F)
    (T c : ℕ) (hT : 1 ≤ T) (ht : ∀ g, t g ≤ T)
    (idx : I ≃ Σ g, Fin (t g) × D)
    (raw : S → ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) F)
    (block : ∀ g u (i j : Fin (t g) × D), i.1 ≠ j.1 → raw u g i j = 0)
    (H : ℝ) (hh : 0 ≤ H)
    (hrow : ∀ g i, groupRankHeight (F := F)
      (fun z => ∃ u k r, raw u g (i,k) (i,r) = z) H)
    (b : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ)
    (bad : ∀ g, FinitePlace F → Finset (Fin (t g)))
    (bad' : ∀ g, InfinitePlace F → Finset (Fin (t g)))
    (hc : ∀ g l, (bad g l).card ≤ c) (hc' : ∀ g l, (bad' g l).card ≤ c)
    (reg : ∀ g (l : FinitePlace F) u i, i ∉ bad g l → ∀ k r,
      max 1 (groupRankAbs l (raw u g (i,k) (i,r))) ≤ (2 : ℝ) ^ b l)
    (reg' : ∀ g (l : InfinitePlace F) u i, i ∉ bad' g l → ∀ k r,
      max 1 ‖l.embedding (raw u g (i,k) (i,r))‖ ≤ (2 : ℝ) ^ a l) :
    ∃ C : ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) F,
      (∀ g, (1 - C g).rank ≤ c * Fintype.card D) ∧
      (1 - sumGrid idx C).rank ≤ (∑ _g : G, c * Fintype.card D) ∧
      (∀ (l : FinitePlace F) (u : S) i j,
        groupRankAbs l ((sumGrid idx (raw u) * sumGrid idx C) i j) ≤
          max (groupRankAbs l ((2 : F) ^ (⌈(T : ℝ) * H + Real.logb 2 ((Module.finrank ℚ F : ℝ) * Q484.Division.rootDiscr F)⌉₊ + 1)))⁻¹
            ((2 : ℝ) ^ b l * (groupRankAbs l ((T.factorial : F) ^ c))⁻¹)) ∧
      (∀ (l : InfinitePlace F) (u : S) i j,
        ‖l.embedding ((sumGrid idx (raw u) * sumGrid idx C) i j)‖ ≤
          (2 : ℝ) ^ a l * (2 * (T : ℝ)) ^ (3*c+2)) := by
  have hf : ∀ g (l : FinitePlace F) u i, i ∉ bad g l → ∀ k r,
      max 1 (l (raw u g (i,k) (i,r))) ≤ (2 : ℝ) ^ (b l * groupRankDegree l) := by
    intro g l u i hi k r
    obtain ⟨h1,h2⟩ := max_le_iff.mp (reg g l u i hi k r)
    refine max_le ?_ ((groupRankNorm_single l _ (groupRankDegree_pos l) _ _).mp h2)
    have h := groupRankNorm_single l _ (groupRankDegree_pos l) 1 (b l)
    simpa only [map_one, Real.one_rpow] using
      h.mp (by simpa only [map_one, Real.one_rpow] using h1)
  obtain ⟨C,hr,htot,hfin,hinf⟩ := groupRankSigned fw T c hT ht idx raw block H hh
    (fun g i => (hrow g i).bits) (fun l => b l * groupRankDegree l) a
    bad bad' hc hc' hf reg'
  refine ⟨C,hr,htot,?_,hinf⟩
  intro l u i j
  exact (groupRankNorm l _ (groupRankDegree_pos l) _ _ _ (b l)).mpr (hfin l u i j)

#print axioms commonRightCorrection

end Q484.Local
