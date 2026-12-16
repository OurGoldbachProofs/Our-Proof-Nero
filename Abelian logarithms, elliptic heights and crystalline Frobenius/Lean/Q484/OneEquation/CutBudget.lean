import Q484.CompareFull.TestBudget
import Q484.General.Section
import Q484.Readout.Functional
import Q484.Scales.Height
import Q484.Stopping.ComplexRank

namespace Q484.OneEquation
open Filter Q484.Main Q484.Scales Q484.Stopping Q484.Readout
open scoped Classical
set_option maxHeartbeats 1400000

theorem cut_ne_bot {d₀ k : ℕ} (F : Set ((Fin k → Fin d₀) → ℤ))
    (c : (Fin k → Fin d₀) → ℚ)
    (h : 2 ≤ Module.finrank ℂ (equationSpace ℂ F)) :
    (equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c) :
      Submodule ℚ ((Fin k → Fin d₀) → ℚ)) ≠ ⊥ := by
  intro hzero
  let f := (rationalFunctional ℚ c).comp (equationSpace ℚ F).subtype
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply sub_eq_zero.mp
    have hm : x.val - y.val ∈ equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c) := by
      refine ⟨(equationSpace ℚ F).sub_mem x.property y.property, LinearMap.mem_ker.mpr ?_⟩
      rw [map_sub]
      exact sub_eq_zero.mpr he
    rw [hzero] at hm
    exact hm
  have hr := h.trans (complex_rank_le_integral F)
  rw [← rational_equation_rank] at hr
  have hl := hr.trans (LinearMap.finrank_le_finrank_of_injective hi)
  simpa using hl

/-- The same selected scales pay for one fixed rational cut. The threshold
is simultaneous for all moduli and all subgroups meeting the index test. -/
theorem cutBudget {d₀ k p b d : ℕ}
    {e : Fin k → Fin d₀} {x : (Fin k → Fin d₀) → ℂ}
    {G : Set ((Fin k → Fin d₀) → ℤ)} {j q : ℕ → ℕ} {P : ℕ → Finset ℕ}
    (hd : d = d₀ ^ k) (hk : 0 < k) (hb : 0 < b)
    (c : (Fin k → Fin d₀) → ℚ)
    (sel : ∀ᶠ r in atTop, General.DenseSelectedAt e x G k p b d r (j r) (q r) (P r)) :
    let F := fun r => General.stageSystem x G d (level b d) (cutoff b) r (j r)
    ∀ᶠ r in atTop, ∀ {N : ℕ} (S' : AddSubgroup ((Fin k → Fin d₀) → ZMod N)),
      let W' := equationSpace ℚ (F r) ⊓ LinearMap.ker (rationalFunctional ℚ c)
      W' ≠ ⊥ →
      degree b r (j r) ≤ (S' ⊔ (MovingCompare.lattice W').toAddSubgroup.map
        (reduceIntegral N)).index →
      MovingCompare.satisfies S' (degree b r (j r) : ℝ) (1/2) W' := by
  intro F
  have hj := sel.mono fun _ hs => hs.stage
  have hd₀ : 0 < d₀ := Nat.pos_of_ne_zero fun hz => by
    obtain ⟨r,hr⟩ := hj.exists
    rw [hd, hz, zero_pow hk.ne'] at hr
    exact Nat.not_lt_zero _ hr
  have hcard : d = Fintype.card (Fin k → Fin d₀) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hd]
  have hbnd := CompareFull.testBudget hd₀ hk
    (b := fun r => (2:ℝ)^Scales.count b r (j r))
    (D := fun r => (degree b r (j r) : ℝ))
    (Eventually.of_forall fun _ => one_le_pow₀ (by norm_num))
    (height_littleO hb hj) (tendsto_natCast_atTop_atTop.comp (degree_top_stages hb hj))
  filter_upwards [sel,hbnd,General.section_basis hb hcard (rationalFunctional ℚ c)]
    with r hs htest hbase
  intro N S' W' hw hi
  obtain ⟨w,B,hB,span⟩ := hbase (j r) (F r) hs.rows
  have hpos : 0 < w := Nat.pos_of_ne_zero fun hz => by
    subst w
    apply hw
    exact span.trans (by simp)
  refine htest N S' W' w hpos B ?_ (by exact_mod_cast hi)
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro y
  rw [Int.norm_eq_abs]
  exact_mod_cast hB i y

end Q484.OneEquation
#print axioms Q484.OneEquation.cut_ne_bot
#print axioms Q484.OneEquation.cutBudget
