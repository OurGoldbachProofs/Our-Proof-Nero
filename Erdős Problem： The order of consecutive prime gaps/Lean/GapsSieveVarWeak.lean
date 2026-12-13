import GapsSieveVarWeakLocal
import GapsSieveHarmonic
namespace Gaps.Sieve
theorem oscillation_error {u v a b x y t r c : ℝ}
    (h₁ : a ≤ u) (h₂ : u ≤ a + r)
    (h₃ : b ≤ v) (h₄ : v ≤ b + r)
    (ha : |x - c * (v-u)| ≤ t * (v-u))
    (hb : |y - c * (b-a)| ≤ t * (b-a))
    (ht : 0 ≤ t) :
    |x-y| ≤ 2*t*(b-a) + (t + |c|)*r := by
  have h : |c*((v-u)-(b-a))| ≤ |c| *r := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg c)
  have h' := mul_le_mul_of_nonneg_left (show v-u ≤ b-a+r by linarith) ht
  rw [abs_le] at ha hb h ⊢
  constructor <;> linarith
end Gaps.Sieve
open Filter MeasureTheory
namespace Gaps.Sieve

def PrefixBounds (C : ℝ) : Prop :=
  ∀ {s ε : ℝ}, 0 ≤ s → 0 < ε →
    ∀ᶠ N : ℕ in atTop, ∀ W : ℕ, 0 < W → (W:ℝ) ≤ (N:ℝ)^C →
    s ≤ ((W:ℝ)/W.totient) / Real.log N * mass W ⌊(N:ℝ)^s⌋₊ ∧
    ((W:ℝ)/W.totient) / Real.log N * mass W ⌊(N:ℝ)^s⌋₊ ≤ s + ε

private theorem step_error {C : ℝ} (bounds : PrefixBounds C)
    {a b τ ε : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (ht : 0 < τ) (he : 0 < ε) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b)
    (osc : ∀ t ∈ Set.Icc a b, |f t - f a| ≤ τ) :
    ∀ᶠ N : ℕ in atTop, ∀ W : ℕ, 0 < W → (W:ℝ) ≤ (N:ℝ)^C →
    |((W:ℝ)/W.totient) / Real.log N * (weightedMass W N b f - weightedMass W N a f) -
      ∫ t in a..b, f t| ≤ 2*τ*(b-a) + ε := by
  have hp : 0 < τ + |f a| := by positivity
  have hr := div_pos he hp
  filter_upwards [bounds ha hr, bounds (ha.trans hab) hr, eventually_gt_atTop (1:ℕ)] with N h₁ h₂ hN
  intro W hw hw'
  obtain ⟨au,ua⟩ := h₁ W hw hw'
  obtain ⟨bv,vb⟩ := h₂ W hw hw'
  have hn : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hx := mul_le_mul_of_nonneg_left (weightedMass_variation (W := W) hN hab osc)
    (show 0 ≤ ((W:ℝ)/W.totient) / Real.log N by positivity)
  nth_rw 1 [← abs_of_nonneg (show 0 ≤ ((W:ℝ)/W.totient) / Real.log N by positivity)] at hx
  rw [← abs_mul] at hx
  have hy := integral_variation hab hf osc
  have eq := mul_div_cancel₀ ε hp.ne'
  refine (oscillation_error au ua bv vb ?_ hy ht.le).trans (le_of_eq (congrArg (_ + ·) eq))
  rw [← mul_sub, mul_left_comm (f a), ← mul_sub, mul_left_comm τ]
  exact hx

theorem weightedMass_of_mass {s C ε : ℝ} (bounds : PrefixBounds C)
    (hs : 0 ≤ s) (he : 0 < ε) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 s)) :
    ∀ᶠ N : ℕ in atTop, ∀ W : ℕ, 0 < W → (W:ℝ) ≤ (N:ℝ)^C →
      |((W:ℝ)/W.totient) / Real.log N * weightedMass W N s f - ∫ t in (0:ℝ)..s, f t| ≤ ε := by
  let τ := ε / (4*(s+1))
  have ht : 0 < τ := by unfold τ; positivity
  obtain ⟨δ,hδ,close⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) τ ht
  have integrable : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ s → IntervalIntegrable f volume a b := by
    intro a b ha hab hb
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hf.mono (Set.Icc_subset_Icc ha hb)
  have initial_segment : ∀ n : ℕ, ∀ b ζ : ℝ, 0 ≤ b → b ≤ s → b ≤ n*(δ/2) → 0 < ζ →
      ∀ᶠ N : ℕ in atTop, ∀ W : ℕ, 0 < W → (W:ℝ) ≤ (N:ℝ)^C →
      |((W:ℝ)/W.totient) / Real.log N * weightedMass W N b f - ∫ t in (0:ℝ)..b, f t| ≤
      2*τ*b + ζ := by
    intro n
    induction n with
    | zero =>
      intro b ζ hb _ h hζ
      simp only [Nat.cast_zero,zero_mul] at h
      obtain rfl := le_antisymm h hb
      have hp : 0 < |f 0| + 1 := by positivity
      filter_upwards [bounds (s := 0) le_rfl (div_pos hζ hp)] with N hN
      intro W hw hw'
      obtain ⟨lo,hi⟩ := hN W hw hw'
      rw [weightedMass_zero,intervalIntegral.integral_same,sub_zero,mul_zero,zero_add,
        mul_left_comm,abs_mul,abs_of_nonneg lo]
      rw [zero_add] at hi
      exact (mul_le_mul (show |f 0| ≤ |f 0|+1 by linarith) hi lo hp.le).trans_eq
        (mul_div_cancel₀ ζ hp.ne')
    | succ n ih =>
      intro b ζ hb hb' h hζ
      rw [Nat.cast_succ] at h
      let a := max 0 (b-δ/2)
      have ha : 0 ≤ a := le_max_left _ _
      have hab : a ≤ b := max_le hb (by linarith)
      have hstep : a ≤ n * (δ/2) := max_le (by positivity) (by linarith)
      have osc : ∀ t ∈ Set.Icc a b, |f t - f a| ≤ τ := by
        intro t hmem
        have d : dist t a < δ := by
          rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hmem.1)]
          linarith [hmem.2,show b-δ/2 ≤ a from le_max_right _ _]
        simpa [Real.dist_eq] using (close t ⟨ha.trans hmem.1,hmem.2.trans hb'⟩
          a ⟨ha,hab.trans hb'⟩ d).le
      have hfa := integrable 0 a le_rfl ha (hab.trans hb')
      have hfb := integrable a b ha hab hb'
      filter_upwards [ih a (ζ/2) ha (hab.trans hb') hstep (half_pos hζ),
        step_error bounds ha hab ht (half_pos hζ) hfb osc] with N ha' hstep'
      intro W hw hw'
      rw [← intervalIntegral.integral_add_adjacent_intervals hfa hfb]
      have h₁ := abs_le.mp (ha' W hw hw')
      have h₂ := abs_le.mp (hstep' W hw hw')
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (s/(δ/2))
  have final := initial_segment n s (ε/2) hs le_rfl ((div_lt_iff₀ (half_pos hδ)).mp hn).le (half_pos he)
  filter_upwards [final] with N hN
  intro W hw hw'
  apply (hN W hw hw').trans
  have eq : τ * (4*(s+1)) = ε := div_mul_cancel₀ ε (by positivity)
  linarith

#print axioms weightedMass_of_mass
end Gaps.Sieve
open Filter
namespace Gaps.Sieve

theorem weightedMass_asymp {s C ε : ℝ} (hs : 0 ≤ s) (he : 0 < ε)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 s)) :
    ∀ᶠ N : ℕ in atTop, ∀ W : ℕ, 0 < W → (W:ℝ) ≤ (N:ℝ)^C →
      |((W:ℝ)/W.totient) / Real.log N * weightedMass W N s f - ∫ t in (0:ℝ)..s, f t| ≤ ε := by
  refine weightedMass_of_mass ?_ hs he hf
  intro x ζ hx hζ
  filter_upwards [harmonic_asymp (C := C) hx hζ, eventually_gt_atTop (1:ℕ)] with N h hN
  intro W hw hw'
  have hn := Real.log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
  rw [div_mul_eq_mul_div,le_div_iff₀ hn,div_le_iff₀ hn]
  exact h W hw hw'

#print axioms weightedMass_asymp
end Gaps.Sieve
