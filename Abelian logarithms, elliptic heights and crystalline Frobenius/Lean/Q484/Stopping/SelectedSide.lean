import Q484.Stopping.TargetSide
import Q484.Stopping.TargetTile
import Q484.Main.UniformGraphs

namespace Q484.Stopping
open Q484.Main Q484.Scales Q484.Tensor Q484.Compression Filter
open scoped Classical

set_option maxHeartbeats 1800000 in
theorem selected_side {ι : Type} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {τ : ℂ} {U : Matrix ι ι ℂ} {v : ι → ℂ}
    {p b d : ℕ} {j q : ℕ → ℕ} (hb : 0 < b)
    (hs : ∀ᶠ r in atTop, SelectedAt k τ U v p b d r (j r) (q r)) (a : ℝ) :
    ∀ᶠ r in atTop,
      let F := stageSystem k τ U v d (level b d) (cutoff b) r (j r)
      let P := primeWindowSet (window b r (j r))
      let m := sampledIndex F P (q r)
      let D := degree b r (j r)
      ∀ {w : ℕ} (A : Matrix (Fin k → Letter ι) (Fin w) ℤ),
      (∀ i y, |A y i| ≤ (2:ℤ)^Scales.count b r (j r)) →
      (∀ g i, ‖(A g i : ℂ)‖ ≤ (2:ℝ)^(m^2)) ∧
      ∀ (enum : Fin d ≃ (Fin k → Letter ι)),
      let q₀ := sideMultiplier (fun j => ‖fun t => A (enum t) j‖) D (2*a*k) (1/2)
      (∀ i, q₀ i ≤ m) ∧
      ∀ {G : Type} [AddCommGroup G] [Finite G] (S T : AddSubgroup G),
        S.index = m → tileRows (S ⊔ T).index (∏ i, q₀ i) ≤ m := by
  have H := (selected_scales hb hs).1
  filter_upwards [target_side H a k,eventually_ge_atTop 2,
    (H.D_m 1 (show (0:ℝ)<1 by norm_num)).def zero_lt_one] with r hside hr hD
  intro F P m D w A hA
  have hy : 2 ≤ window b r (j r) := by
    unfold window step
    exact hr.trans (Nat.le_self_pow (by positivity) _)
  have ha (g : Fin k → Letter ι) (i : Fin w) : |A g i| ≤ (D:ℤ) := by
    apply (hA i g).trans
    exact_mod_cast (Nat.pow_le_pow_left hy (Scales.count b r (j r)))
  have hdm : (D : ℝ) ≤ m := by
    change ‖(D:ℝ)^(1:ℝ)‖ ≤ 1 * ‖(m:ℝ)^(1:ℝ)‖ at hD
    simpa using hD
  constructor
  · intro g i
    rw [Complex.norm_intCast]
    have hle : |(A g i : ℝ)| ≤ (D:ℝ) := by exact_mod_cast ha g i
    apply (hle.trans hdm).trans
    have hle' : m ≤ 2^(m^2) := (Nat.le_self_pow (by decide : 2 ≠ 0) m).trans
      (Nat.lt_two_pow_self (n:=m^2)).le
    exact_mod_cast hle'
  · intro enum q₀
    refine ⟨hside _ ?_,?_⟩
    · intro i
      apply (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ D)).mpr
      intro x
      rw [Int.norm_eq_abs]
      exact_mod_cast ha (enum x) i
    · intro G _ _ S T hm
      exact target_tile_rows _ (target_sup_index_le S T hm)

end Q484.Stopping
