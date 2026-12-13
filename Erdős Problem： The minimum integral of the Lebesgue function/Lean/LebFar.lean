import LebFarCompare
import LebFarTransport
import LebFarGrid
import LebFarMass
import LebFarLoss
import LebFarRate
import LebRecipBasic
open Real Filter MeasureTheory
open scoped Real
noncomputable section
namespace Leb
set_option maxHeartbeats 2000000
theorem far_of_inverse
    (prod : ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → ℝ, Interior x →
      integral x ≤ 100 * Real.log n → ∀ t, Real.sqrt 2 / π * r n * w t - D / (n:ℝ)^8 ≤
        Real.sqrt (smoothA x t * smoothB x t))
    (inv : ∀ᶠ M : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∃ L : ℝ → ℝ → ℝ,
      Continuous (Function.uncurry L) ∧ (∀ t s, L t s = L s t) ∧
      (∀ t s, 0 ≤ L t s) ∧ (∀ t s, L t s ≤ 2*K (delta M n) t s) ∧
      (∀ t s, smooth (r n) (fun u => smooth (r n) (L u) s) t =
        H (h n) (delta M n) (a (t-s)) (a (t+s)))) :
    ∀ᶠ M : ℝ in atTop, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ∀ x : Fin n → ℝ, Interior x → integral x ≤ 100 * Real.log n →
      far (delta M n) (zeros n) - C * rate n ≤ far (delta M n) x := by
  obtain ⟨V,hv,mass⟩ := far_mass
  obtain ⟨W,hw,err⟩ := discrepancy_bounds
  obtain ⟨D,hd,lower⟩ := prod
  have hu : 0 ≤ 2+4*D := by positivity
  obtain ⟨C,combine⟩ := far_rate _ _ _ hu hv hw
  filter_upwards [inv,far_loss,eventually_ge_atTop (1:ℝ)] with M hi loss hm
  obtain ⟨B,_,restore⟩ := loss
  refine ⟨(C+B)/4,?_⟩
  have large := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1:ℝ))
  filter_upwards [hi,mass,err,lower,combine,restore,large,eventually_ge_atTop (2:ℕ)]
    with n inverse row error prod cost loss ln hn
  intro x good short
  change 1 ≤ Real.log n at ln
  have np : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have lh : 0 < h n := by unfold h; positivity
  have hr : 0 < r n := Real.exp_pos _
  have ht : r n < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr lh)
  have dp : 0 < delta M n := by unfold delta; positivity
  have db : 1 / (n:ℝ) ≤ delta M n := by
    have e : 1 / (n:ℝ) ≤ 1 := (div_le_iff₀ (by positivity : (0:ℝ)<n)).mpr (by linarith)
    have e' : 1/(n:ℝ) ≤ h n := div_le_div_of_nonneg_right (by linarith) (by positivity)
    unfold delta
    rw [Real.le_sqrt (by positivity) (by positivity)]
    rw [sq]
    exact (mul_le_of_le_one_right (by positivity) e).trans (e'.trans
      ((le_mul_of_one_le_left lh.le hm).trans (le_mul_of_one_le_right (by positivity) ln)))
  obtain ⟨L,cl,sym,pl,ub,invert⟩ := inverse
  obtain ⟨tot,rows⟩ := row _ db L cl ub
  obtain ⟨ce,sup,avg⟩ := error
  have pe : ∀ t, 0 ≤ discrepancy n t := by intro t; unfold discrepancy; positivity
  have linear := (bil_row cl ce (show Continuous w by unfold w; fun_prop) pe rows).trans
    (mul_le_mul_of_nonneg_left avg (by positivity))
  have quad := (bil_mass cl ce pl pe sup).trans (mul_le_mul_of_nonneg_left tot (sq_nonneg _))
  have comparison := Far.bil_comparison np hd cl sym pl (continuous_smoothA x hr ht)
    (continuous_smoothB x hr ht) (continuous_smoothA _ hr ht) (continuous_smoothB _ hr ht)
    (smoothA_nonneg _ hr ht) (smoothB_nonneg _ hr ht) (smoothA_nonneg _ hr ht)
    (smoothB_nonneg _ hr ht) ce (prod x good short)
  have final : bil L (smoothA (zeros n)) (smoothB (zeros n)) ≤
      bil L (smoothA x) (smoothB x) + C * rate n := by
    rw [add_assoc] at comparison
    exact comparison.trans (add_le_add_right ((add_le_add
      (mul_le_mul_of_nonneg_left linear (by positivity))
      (mul_le_mul_of_nonneg_left quad (by positivity))).trans cost) _)
  let H' := fun t s => H (h n) (delta M n) (a (t-s)) (a (t+s))
  have ca : Continuous a := by unfold a w; fun_prop
  have cf : Continuous (smoothFactor (h n)) := by
    unfold smoothFactor
    fun_prop (disch := intro y; positivity)
  have ch : Continuous (Function.uncurry H') := by
    unfold Function.uncurry H' H Hd
    fun_prop (disch := intro y; positivity)
  have ck : Continuous (Function.uncurry (K (delta M n))) := by
    unfold Function.uncurry K kernel
    fun_prop (disch := intro y; positivity)
  have bound := paired_mono x ch ck (by
    intro t s
    exact sub_nonneg.mp (K_loss lh dp (show 0 ≤ a (t-s) from abs_nonneg _)
      (show 0 ≤ a (t+s) from abs_nonneg _)).1)
  have tr : ∀ y : Fin n → ℝ, paired y H' = bil L (smoothA y) (smoothB y) :=
    fun y => transport y hn cl invert
  change paired (zeros n) _ - paired (zeros n) H' ≤ _ at loss
  rw [tr] at bound loss
  unfold far
  linarith only [bound,loss,final]
#print axioms far_of_inverse
end Leb
