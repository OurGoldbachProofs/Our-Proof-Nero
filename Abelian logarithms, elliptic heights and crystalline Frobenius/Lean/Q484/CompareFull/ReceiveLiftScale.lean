import Q484.CompareFull.ReceiveLogCard
import Q484.CompareFull.ReceiveThreshold
import Q484.CompareFull.ReceiveLift
namespace Q484.CompareFull
open Q484.Stopping Q484.Scales Q484.Smooth Q484.MovingCompare Q484.Local Filter
open scoped Classical
set_option maxHeartbeats 1800000
theorem receiveLiftScale {M D : ℕ → ℕ} (scale : PaperScale M D)
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) (e₁ p : ℕ) {b₀ : ℝ} (hb₀ : 43 ≤ b₀) :
    ∀ᶠ i in atTop,
    let m := M i
    let β := Fin ⌈X m^3⌉₊
    let N := m^k
    let R := smoothR m
    let P := (m:ℝ)*(D i:ℝ)^(2*exponent d k)
    let L := P*R^(b₀-1)
    ∀ [NeZero N] {G : Type} [Fintype G]
      (q : Fin k × β → G → Fin d → ZMod N), (∀ r, Function.Bijective (q r)) →
    ∀ (K : Type) [Field K] [NumberField K],
      (Module.finrank ℚ K:ℝ) + Q484.Division.rootDiscr K ≤ (M i:ℝ)^e₁ →
      1 ≤ L ∧ ballThreshold K ≤ L ∧ Real.log (Fintype.card (JetIndex d (jetOrder m) × G) : ℝ) ≤ L ∧
      P ≤ L ∧ (100 + 8*Real.log p)*L ≤ P*R^b₀*Real.log 2 := by
  filter_upwards [receiveLogCard scale hk hdim, receiveThreshold scale hk hdim e₁,
    scale.m_top.eventually (eventually_ge_atTop 1), scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually
      (eventually_ge_atTop (max 1 ((100 + 8*Real.log p)/Real.log 2)))] with i hi ht hm hd hr
  intro m β N R P L nz G fg q hq K _ _ hfield
  have hR : 1 ≤ R := (le_max_left _ _).trans hr
  have hR0 := zero_lt_one.trans_le hR
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm : (1:ℝ) ≤ m)
    (Real.one_le_rpow (by exact_mod_cast hd) (by unfold exponent; positivity))
  have hL : P ≤ L := le_mul_of_one_le_right (zero_le_one.trans hP)
    (Real.one_le_rpow hR (by linarith))
  refine ⟨hP.trans hL, (ht K hfield).trans hL, (hi q hq).trans hL, hL, ?_⟩
  have h : 100 + 8*Real.log p ≤ R*Real.log 2 :=
    (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp ((le_max_right _ _).trans hr)
  have hstep : L*R = P*R^b₀ := by
    unfold L
    rw [mul_assoc, ← Real.rpow_add_one hR0.ne', sub_add_cancel]
  rw [← hstep, mul_assoc, mul_comm L]
  exact mul_le_mul_of_nonneg_right h (zero_le_one.trans (hP.trans hL))
#print axioms receiveLiftScale
end Q484.CompareFull
