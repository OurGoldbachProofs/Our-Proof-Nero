import Q484.Quant.PrimeInvariance
import Q484.Main.PrimeStability

namespace Q484.Quant
open Q484.Stopping Q484.Main Filter Finset
open scoped Classical

/-- Rounding down the real endpoint only costs a factor of two in density. -/
theorem real_prime_window :
    ∀ᶠ y : ℝ in atTop,
      let P := primeWindowSet ⌊y⌋₊
      Real.log 2 / 40 * y / Real.log y ≤ P.card ∧ P.Nonempty ∧
      (∀ p ∈ P, y < p ∧ (p : ℝ) ≤ 2 * y ∧ Nat.Prime p) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 Q484.Scales.eventually_prime_density
  filter_upwards [eventually_ge_atTop (N : ℝ), eventually_ge_atTop (3 : ℝ)] with y hn hy
  intro P
  have hy0 : 0 ≤ y := by linarith
  have hu := Nat.floor_le hy0
  have hd := Nat.lt_floor_add_one y
  have hf : 1 < (⌊y⌋₊ : ℝ) := by linarith
  have hl := Real.log_pos hf
  have hlog := Real.log_le_log (zero_lt_one.trans hf) hu
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hc : Real.log 2 / 40 * y / Real.log y ≤ (P.card : ℝ) := by
    refine le_trans ?_ (hN ⌊y⌋₊ (Nat.le_floor hn))
    rw [← mul_div_assoc]
    have hhalf : y ≤ 2 * (⌊y⌋₊ : ℝ) := by linarith
    have hnum : Real.log 2 / 40 * y ≤ Real.log 2 / 20 * (⌊y⌋₊ : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hhalf h2.le]
    exact (div_le_div_of_nonneg_right hnum (hl.le.trans hlog)).trans
      (div_le_div_of_nonneg_left (by positivity) hl hlog)
  refine ⟨hc, Finset.card_pos.mp ?_, ?_⟩
  · have hp : 0 < (P.card : ℝ) :=
      lt_of_lt_of_le (div_pos (mul_pos (by positivity) (by linarith)) (hl.trans_le hlog)) hc
    exact_mod_cast hp
  · intro p hp
    obtain ⟨ha,hb,hp'⟩ := primeWindow_mem hp
    have hs : (⌊y⌋₊ : ℝ) + 1 ≤ p := by exact_mod_cast Nat.succ_le_of_lt ha
    have ht : (p : ℝ) ≤ 2 * (⌊y⌋₊ : ℝ) := by exact_mod_cast hb
    exact ⟨hd.trans_le hs, ht.trans (by linarith), hp'⟩

/-- A sublinear power bound for the logarithm of a minor suffices. -/
theorem window_minor_allowance {s : ℝ} (hs : s < 1) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ y : ℝ in atTop, ∀ d : ℕ, (d : ℝ) ≤ C * y ^ s →
      2 * (d : ℝ) ≤ Real.log 2 / 40 * y / Real.log y := by
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have ht := (isLittleO_log_rpow_atTop (sub_pos.mpr hs)).tendsto_div_nhds_zero
  filter_upwards [eventually_gt_atTop (1 : ℝ), ht.eventually
    (gt_mem_nhds (show 0 < Real.log 2 / 40 / (2 * C) by positivity))] with y hy h
  intro d hd
  have hp := zero_lt_one.trans hy
  change Real.log y / y ^ (1 - s) < Real.log 2 / 40 / (2 * C) at h
  rw [Real.rpow_sub hp, Real.rpow_one, div_div_eq_mul_div,
    div_lt_div_iff₀ hp (by positivity)] at h
  rw [le_div_iff₀ (Real.log_pos hy)]
  linarith [mul_le_mul_of_nonneg_right hd (Real.log_pos hy).le]

/-- Specialization to the actual primes, with a uniform minor-size allowance. -/
theorem window_prime_invariance {β L a : ℝ} (hb : 0 < β) (hb' : β < 1)
    (hl : 0 < L) (hg : L * β < a) (V : ℝ) :
    ∀ᶠ y : ℝ in atTop, ∀ {κ G : Type} [Fintype κ] [Group G] [Fintype G]
    (F : Set (κ → ℤ)) (A : Matrix κ κ ℤ)
    (T : (κ → ℂ) →ₗ[ℂ] (κ → ℂ))
    (hT : ∀ v : κ → ℤ, T (fun i => (v i : ℂ)) = fun i => (A.mulVec v i : ℂ))
    (R M d : ℕ) (hR : ∀ f ∈ F, ∀ i, (f i).natAbs ≤ R)
    (hA : ∀ i j, |A i j| ≤ (M : ℤ))
    (hsize : ∀ n m : ℕ, n + m = Fintype.card κ →
      Fintype.card κ * (R * (Fintype.card κ * (M * (n.factorial * R ^ n * m)))) ≤ 2 ^ d)
    (hd : 2 * (d : ℝ) ≤ Real.log 2 / 40 * y / Real.log y)
    (B : ∀ p : ↥(primeWindowSet ⌊y⌋₊), Submodule (ZMod p.val) (κ → ZMod p.val))
    [∀ p : ↥(primeWindowSet ⌊y⌋₊), Fintype (B p →ₗ[ZMod p.val] reducedEquationLattice p.val F)]
    (h : ∀ p : ↥(primeWindowSet ⌊y⌋₊), IsCompl (reducedEquationLattice p.val F) (B p))
    (ρ : ∀ p : ↥(primeWindowSet ⌊y⌋₊), G →* ((κ → ZMod p.val) ≃ₗ[ZMod p.val] (κ → ZMod p.val)))
    (hρ : ∀ p : ↥(primeWindowSet ⌊y⌋₊), ∃ (g : G) (c : ZMod p.val), ∀ v : κ → ZMod p.val,
      (A.map (Int.castRingHom (ZMod p.val))).mulVec v = c • ρ p g v)
    (upper : ∀ z : ∀ p : ↥(primeWindowSet ⌊y⌋₊), B p →ₗ[ZMod p.val] reducedEquationLattice p.val F,
      ((univ.filter (fun g => complementEvent
        (fun p : ↥(primeWindowSet ⌊y⌋₊) => reducedEquationLattice p.val F) B h ρ
          (groupCount β y) g z)).card : ℝ) / (univ : Finset G).card ≤ V * stageD β L y ^ (-a)),
    ∀ v ∈ equationSpace ℂ F, T v ∈ equationSpace ℂ F := by
  have hc : 0 < Real.log 2 / 40 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  filter_upwards [real_prime_window, prime_invariance hb hb' hl hc hg V] with y hy hprime
  intro κ G _ _ _ F A T hT R M d hR hA hsize hd B _ h ρ hρ upper
  obtain ⟨hcount,hne,hbound⟩ := hy
  exact hprime F A T hT R M d hR hA hsize (primeWindowSet ⌊y⌋₊)
    (by exact_mod_cast hd.trans hcount) hne B h ρ hρ hcount
    (fun p hp => (hbound p hp).2.1) upper

end Q484.Quant
