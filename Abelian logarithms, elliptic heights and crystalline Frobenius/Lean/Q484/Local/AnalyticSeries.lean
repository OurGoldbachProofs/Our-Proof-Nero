import Q484.Local.JetError
import Q484.Local.Monomial

namespace Q484.Local

variable {K : Type*} [NormedField K]

/-- A geometric bound on the degree-n coefficients controls the Gauss
norm on any disk whose radius times the growth factor is at most one. -/
theorem degreeGaussBound (coeff : ℕ → K) {M B δ : ℝ}
    (hm : 0 ≤ M) (hb : 0 ≤ B) (hd : 0 ≤ δ) (radius : B * δ ≤ 1)
    (growth : ∀ n, ‖coeff n‖ ≤ M * B ^ n) (n : ℕ) :
    ‖coeff n‖ * δ ^ n ≤ M := by
  calc
    _ ≤ M * B ^ n * δ ^ n :=
      mul_le_mul_of_nonneg_right (growth n) (pow_nonneg hd n)
    _ = M * (B * δ) ^ n := by rw [mul_pow, mul_assoc]
    _ ≤ M := mul_le_of_le_one_right hm
      (pow_le_one₀ (mul_nonneg hb hd) radius)

/-- Convergence along a line, with the homogeneous components already
evaluated on the direction vector. -/
theorem degreeSeriesSummable [CompleteSpace K] (coeff : ℕ → K) (z : K)
    {M B r δ : ℝ} (hb : 0 ≤ B) (hz : ‖z‖ ≤ r) (margin : r < δ)
    (radius : B * δ ≤ 1) (growth : ∀ n, ‖coeff n‖ ≤ M * B ^ n)
    (hm : 0 ≤ M) :
    Summable (fun n : ℕ => coeff n * z ^ n) := by
  have hr := (norm_nonneg z).trans hz
  have hlt : B * r < 1 := by
    rcases hb.eq_or_lt with h | h
    · rw [← h, zero_mul]
      exact zero_lt_one
    · exact (mul_lt_mul_of_pos_left margin h).trans_le radius
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (mul_nonneg hb hr) hlt).mul_left M) ?_
  intro n
  change ‖coeff n * z ^ n‖ ≤ M * (B * r) ^ n
  rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
  exact mul_le_mul (growth n) (pow_le_pow_left₀ (norm_nonneg z) hz _)
    (pow_nonneg (norm_nonneg z) _) (mul_nonneg hm (pow_nonneg hb _))

/-- Lines 980–996 for the series grouped by degree. The identification
of its sum with the geometric chart is separate. -/
theorem degreeSeriesTail [CompleteSpace K]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (coeff : ℕ → K) (z : K) (A : ℕ)
    {M B r δ : ℝ} (hm : 0 ≤ M) (hb : 0 ≤ B) (hz : ‖z‖ ≤ r)
    (margin : r < δ) (radius : B * δ ≤ 1)
    (growth : ∀ n, ‖coeff n‖ ≤ M * B ^ n) :
    ‖(∑ n ∈ Finset.range (A + 1), coeff n * z ^ n) -
      ∑' n : ℕ, coeff n * z ^ n‖ ≤ M * (r / δ) ^ (A + 1) := by
  have hr := (norm_nonneg z).trans hz
  refine taylorGaussTail ultra coeff (fun n => z ^ n) (fun n => n) A
    (Finset.range (A + 1)) (fun _ h => Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    hm hr margin (degreeGaussBound coeff hm hb (hr.trans margin.le) radius growth)
    ?_ (degreeSeriesSummable coeff z hb hz margin radius growth hm).hasSum
  intro n
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg z) hz n

/-- Matrix replacement for a line through the parameter origin.
The equality with the series sum is a chart identity. Its convergence
and the required precision follow here from the geometric growth. -/
theorem degreeJetPrecision [CompleteSpace K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (L original correction lift : Matrix ι ι K)
    (coeff : ι → ι → ℕ → K) (z : K)
    {B r δ H c P C : ℝ} (hb : 0 ≤ B) (hz : ‖z‖ ≤ r) (margin : r < δ)
    (radius : B * δ ≤ 1) (ratio : r / δ ≤ (2 : ℝ) ^ (-c))
    (hp : 0 ≤ P) (hc : 0 < c) (small : H ≤ P) (scale : 41 ≤ c * C)
    (growth : ∀ i j n, ‖coeff i j n‖ ≤ (2 : ℝ) ^ H * B ^ n)
    (chart : ∀ i j, (∑' n : ℕ, coeff i j n * z ^ n) = original i j) :
    let sample : Matrix ι ι K := Matrix.of fun i j =>
      ∑ n ∈ Finset.range (⌈C * P⌉₊ + 1), coeff i j n * z ^ n
    (∀ i j, ‖(L - original + sample * (1 - correction) - lift) i j‖ ≤
      (2 : ℝ) ^ (-40 * P)) →
    ∀ i j, ‖(L - (sample * correction + lift)) i j‖ ≤ (2 : ℝ) ^ (-40 * P) := by
  have hr := (norm_nonneg z).trans hz
  have hm : 0 ≤ (2 : ℝ) ^ H := by positivity
  refine corrected_jet_error ultra L original correction lift coeff
    (fun n => z ^ n) (fun n => n) ⌈C * P⌉₊ (Finset.range (⌈C * P⌉₊ + 1))
    (fun _ h => Finset.mem_range.mpr (Nat.lt_succ_of_le h)) hm hr margin
    (fun i j => degreeGaussBound _ hm hb (hr.trans margin.le) radius (growth i j))
    ?_ ?_ (taylorPrecision hr (hr.trans_lt margin) le_rfl ratio
      (taylorOrderBudget hp hc small scale))
  · intro n
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg z) hz n
  · intro i j
    rw [← chart i j]
    exact (degreeSeriesSummable _ z hb hz margin radius (growth i j) hm).hasSum

end Q484.Local
