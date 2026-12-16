import Mathlib

namespace Q484.Stopping

/- Q484_Heights_Frobenius.tex, lines 1248–1255. A sample consists of
one independent choice at each prime in each disjoint block. The factor
1 - ∏ miss is the indicator of at least one success for 0/1 miss values. -/

theorem group_sample_mass {G : Type*} [Fintype G] [DecidableEq G]
    {I : G → Type*} [∀ g, Fintype (I g)] [∀ g, DecidableEq (I g)]
    {C : (g : G) → I g → Type*} [∀ g i, Fintype (C g i)]
    (weight miss : (g : G) → (i : I g) → C g i → ℝ)
    (norm : ∀ g i, ∑ c, weight g i c = 1) :
    (∑ choice : (g : G) → (i : I g) → C g i,
      ∏ g, ((∏ i, weight g i (choice g i)) *
        (1 - ∏ i, miss g i (choice g i)))) =
      ∏ g, (1 - ∏ i, ∑ c, weight g i c * miss g i c) := by
  classical
  rw [← Fintype.prod_sum (fun g (f : (i : I g) → C g i) =>
    (∏ i, weight g i (f i)) * (1 - ∏ i, miss g i (f i)))]
  refine Finset.prod_congr rfl ?_
  intro g _
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (weight g),
    ← Fintype.prod_sum (fun i c => weight g i c * miss g i c)]
  simp [norm]

theorem group_failure_bound {I : Type*} (s : Finset I) (p : I → ℝ)
    (hp : ∀ i ∈ s, p i ≤ 1) {x : ℝ} (hx : x ≤ ∑ i ∈ s, p i) :
    (∏ i ∈ s, (1 - p i)) ≤ Real.exp (-x) := by
  calc
    _ ≤ ∏ i ∈ s, Real.exp (-p i) := by
      refine Finset.prod_le_prod₀ (fun i hi => sub_nonneg.mpr (hp i hi)) ?_
      intro i _
      linarith [Real.add_one_le_exp (-p i)]
    _ = Real.exp (-(∑ i ∈ s, p i)) := by
      rw [← Real.exp_sum, Finset.sum_neg_distrib]
    _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg hx)

theorem group_half_bound {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have h : Real.exp (-x) ≤ 1 - x / 2 := by
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos x)]
    calc
      1 ≤ (1 - x / 2) * (x + 1) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (by linarith)
  linarith

theorem group_success_lower {G I : Type*} (groups : Finset G)
    (block : G → Finset I) (p : I → ℝ) (hp : ∀ i, p i ≤ 1)
    {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (mass : ∀ g ∈ groups, x ≤ ∑ i ∈ block g, p i) :
    (x / 2) ^ groups.card ≤
      ∏ g ∈ groups, (1 - ∏ i ∈ block g, (1 - p i)) := by
  calc
    _ ≤ (1 - Real.exp (-x)) ^ groups.card :=
      pow_le_pow_left₀ (by positivity) (group_half_bound h0 h1) _
    _ = ∏ _g ∈ groups, (1 - Real.exp (-x)) := by rw [Finset.prod_const]
    _ ≤ _ := by
      refine Finset.prod_le_prod₀ (fun _ _ =>
        le_trans (by positivity : 0 ≤ x / 2) (group_half_bound h0 h1)) ?_
      intro g hg
      exact sub_le_sub_left (group_failure_bound (block g) p
        (fun i _ => hp i) (mass g hg)) 1

theorem group_log_budget {D x a : ℝ} (t : ℕ) (hD : 0 < D) (hx : 0 < x)
    (budget : (t : ℝ) * Real.log (2 / x) ≤ a / 2 * Real.log D) :
    D ^ (-a / 2) ≤ (x / 2) ^ t := by
  rw [Real.rpow_def_of_pos hD, ← Real.exp_log (show 0 < (x / 2) ^ t by positivity),
    Real.log_pow, Real.exp_le_exp]
  rw [Real.log_div (by norm_num) hx.ne'] at budget
  rw [Real.log_div hx.ne' (by norm_num)]
  linarith

end Q484.Stopping
