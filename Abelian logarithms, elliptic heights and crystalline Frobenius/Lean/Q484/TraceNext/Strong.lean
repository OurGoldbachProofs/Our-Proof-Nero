import Q484.Scales.Absorption

namespace Q484.TraceNext
open Q484.Scales Filter Real

set_option maxHeartbeats 1400000

/-- Rectangular compression, lines 595–630. The sampled direction may
also incur a perturbation of size 2^(-m^3). The two first conclusions
match the tower and letter tolerances; the last is orbit_chain.hprec. -/
theorem strongTransfer {m D : ℕ → ℕ} (h : PaperScale m D)
    {a E : ℝ} (ha : 0 < a) (hE : 0 ≤ E) (target : ℝ) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let P := precision a (m i) (D i)
      let T := max E target + 2
      let tol := (2:ℝ)^(-3*P*R^T)
      ∀ dist perturb : ℝ,
        dist ≤ (2:ℝ)^(-(P*R^(T+1))) → perturb ≤ (2:ℝ)^(-((m i:ℝ)^3)) →
        dist + perturb ≤ (2:ℝ)^(-4*P*R^T) ∧
        (2:ℝ)^(P*R^E) * (dist + perturb) ≤ tol ∧
        (∀ x y z loss : ℝ, x ≤ tol → y ≤ tol → z ≤ tol → loss ≤ P*R^E →
          (x+y+z) * (2:ℝ)^loss ≤ (2:ℝ)^(-(P*R^target))) := by
  filter_upwards [h.precision_square a (max E target + 2),
    h.m_top.eventually (eventually_ge_atTop 5),
    h.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 5)] with i hs hm hd hr
  intro R P T tol dist perturb hdist hpert
  have h2 : (0:ℝ) < 2 := by norm_num
  have hm' : 5 ≤ (m i:ℝ) := by exact_mod_cast hm
  have hd' : 1 ≤ (D i:ℝ) := by exact_mod_cast hd
  have hp : (m i:ℝ) ≤ P := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow hd' (by positivity : 0 ≤ 2*a))
  have hp0 : 0 ≤ P := by linarith
  have hr5 : 5 ≤ R := hr
  have hr1 : 1 ≤ R := by linarith
  have hr0 : 0 < R := by linarith
  have ht : 0 ≤ T := by unfold T; linarith [le_max_left E target]
  have hw : 5 ≤ P*R^T := hm'.trans (hp.trans
    (le_mul_of_one_le_right hp0 (Real.one_le_rpow hr1 ht)))
  have he : P*R^E ≤ P*R^T := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hr1 (by unfold T; linarith [le_max_left E target])) hp0
  have htarg : P*R^target ≤ P*R^T := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hr1 (by unfold T; linarith [le_max_right E target])) hp0
  have hdist' : dist ≤ (2:ℝ)^(-5*P*R^T) := by
    refine hdist.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    rw [Real.rpow_add hr0, Real.rpow_one, ← mul_assoc P]
    linarith only [mul_le_mul_of_nonneg_left hr5 (by linarith : 0 ≤ P*R^T)]
  have hpert' : perturb ≤ (2:ℝ)^(-5*P*R^T) := by
    refine hpert.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    change P*R^T ≤ (m i:ℝ)^2 at hs
    rw [show (m i:ℝ)^3 = (m i:ℝ)^2 * (m i:ℝ) by ring]
    linarith only [hs, mul_le_mul_of_nonneg_left hm' (sq_nonneg (m i:ℝ))]
  have hdirect : dist + perturb ≤ (2:ℝ)^(-4*P*R^T) := by
    refine (add_le_add hdist' hpert').trans ?_
    rw [← two_mul]
    conv_lhs => lhs; rw [← Real.rpow_one (2:ℝ)]
    rw [← Real.rpow_add h2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hw])
  refine ⟨hdirect, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left hdirect (by positivity : 0 ≤ (2:ℝ)^(P*R^E))).trans ?_
    rw [← Real.rpow_add h2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [he])
  · intro x y z loss hx hy hz hloss
    have htol : 0 ≤ tol := by unfold tol; positivity
    have hsum : x+y+z ≤ (2:ℝ)^((2:ℝ)+(-3*P*R^T)) := by
      rw [Real.rpow_add h2, Real.rpow_two]
      change x+y+z ≤ (2:ℝ)^2 * tol
      linarith only [hx,hy,hz,htol]
    refine (mul_le_mul_of_nonneg_right hsum (by positivity : 0 ≤ (2:ℝ)^loss)).trans ?_
    rw [← Real.rpow_add h2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hloss,he,htarg,hw])

/-- The indices include the grid, embedding and node. The same family
of spaces is used at every requested output exponent. -/
theorem strongSamples {m D : ℕ → ℕ} (h : PaperScale m D)
    {a E : ℝ} (ha : 0 < a) (hE : 0 ≤ E)
    {I : ℕ → Type*} (dist perturb : ∀ i, I i → ℝ)
    (sample : ∀ c : ℝ, 0 < c → ∀ᶠ i in atTop, ∀ j : I i,
      dist i j ≤ (2:ℝ)^(-(precision a (m i) (D i) * smoothR (m i)^c)))
    (changeDir : ∀ᶠ i in atTop, ∀ j : I i, perturb i j ≤ (2:ℝ)^(-((m i:ℝ)^3)))
    (target : ℝ) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let P := precision a (m i) (D i)
      let T := max E target + 2
      let tol := (2:ℝ)^(-3*P*R^T)
      ∀ j : I i,
        dist i j + perturb i j ≤ (2:ℝ)^(-4*P*R^T) ∧
        (2:ℝ)^(P*R^E) * (dist i j + perturb i j) ≤ tol ∧
        (∀ x y z loss : ℝ, x ≤ tol → y ≤ tol → z ≤ tol → loss ≤ P*R^E →
          (x+y+z) * (2:ℝ)^loss ≤ (2:ℝ)^(-(P*R^target))) := by
  filter_upwards [strongTransfer h ha hE target, changeDir,
    sample (max E target + 2 + 1) (by linarith [le_max_left E target])] with i run hp hd
  intro R P T tol j
  exact run _ _ (hd j) (hp j)

end Q484.TraceNext
