import GapsSieveFinal
import GapsSieveVar
import GapsSieveCRTResidue
import GapsBVInterface
import GapsPNT
import GapsAppPerm
open Finset Filter
namespace Gaps.Sieve

def UniformEstimates : Prop := ∀ᶠ m : ℕ in atTop, ∀ K : ℕ, 191*(m:ℝ) ≤ Real.log K →
  Real.log K ≤ 193*m → ∃ w : ℕ, ∃ c C : ℝ, 0<c ∧ 0<C ∧ ClassEstimate m K w c C

theorem uniform_from_bv (hb : BombieriVinogradov)
    : UniformEstimates := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp var_estimates
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop 3] with m hm h3
  intro K lo hi
  have mpos : (3:ℝ) ≤ m := by exact_mod_cast h3
  have kpos : 0 < (K:ℝ) := by
    by_contra! bad
    have eq := le_antisymm bad (Nat.cast_nonneg K)
    rw [eq,Real.log_zero] at lo
    linarith
  have le : m ≤ K := by
    have hh := Real.log_le_sub_one_of_pos kpos
    exact_mod_cast (show (m:ℝ) ≤ K by linarith)
  apply sieve_moments_for (h3.trans le) (by omega) le lo hi
    (hL K (hm.trans le)) _ (dyadic_pnt.mono fun _ hp => hp.1)
  exact bv_of_bv hb

theorem UniformEstimates.bounded (est : UniformEstimates) (D : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ K : ℕ, |Real.log K / 64 - 3*m| ≤ D →
      ∃ w : ℕ, ∃ c C : ℝ, 0<c ∧ 0<C ∧ ClassEstimate m K w c C := by
  filter_upwards [est,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (64*D))] with m h hm
  intro K hr
  obtain ⟨a,b⟩ := abs_le.mp hr
  exact h K (by linarith) (by linarith)

theorem UniformEstimates.fixed (est : UniformEstimates) (D : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ K : ℕ, |Real.log K / 64 - 3*m| ≤ D → FixedMoments m K := by
  filter_upwards [est.bounded D] with m h
  intro K hr
  obtain ⟨_,_,_,_,_,s⟩ := h K hr
  exact s.for_fixed.fixed

#print axioms uniform_from_bv
#print axioms UniformEstimates.fixed
end Gaps.Sieve
