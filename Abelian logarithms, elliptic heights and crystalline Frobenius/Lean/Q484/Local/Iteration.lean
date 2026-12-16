import Q484.Local.AnalyticSeries

namespace Q484.Local

variable {σ K R : Type*} [NormedField K] [CommRing R] [Algebra K R]

/-- Weighted polynomial presentations in the chart algebra R, allowing
relations. A generator of weight w can be used on a disk of radius w. -/
inductive ChartBound {K : Type*} [NormedField K] {R : Type*} [CommRing R]
    [Algebra K R] (X : σ → R) (w : σ → ℝ) : R → ℝ → Prop
  | scalar (a : K) : ChartBound (K := K) X w (algebraMap K R a) ‖a‖
  | gen (i : σ) : ChartBound (K := K) X w (X i) (w i)
  | add {f g : R} {s t : ℝ} : ChartBound (K := K) X w f s → ChartBound (K := K) X w g t →
      ChartBound (K := K) X w (f + g) (max s t)
  | mul {f g : R} {s t : ℝ} : ChartBound (K := K) X w f s → ChartBound (K := K) X w g t →
      ChartBound (K := K) X w (f * g) (s * t)
  | enlarge {f : R} {s t : ℝ} : ChartBound (K := K) X w f s → s ≤ t → ChartBound (K := K) X w f t

variable {X : σ → R} {w : σ → ℝ} {f : R} {s B : ℝ}

theorem chartBound_nonneg (hw : ∀ i, 0 ≤ w i) (h : ChartBound (K := K) X w f s) :
    0 ≤ s := by
  induction h with
  | scalar a => exact norm_nonneg _
  | gen i => exact hw i
  | add _ _ ih _ => exact ih.trans (le_max_left _ _)
  | mul _ _ ih jh => exact mul_nonneg ih jh
  | enlarge _ h ih => exact ih.trans h

theorem chartBound_eval (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (ev : R →ₐ[K] K) (hx : ∀ i, ‖ev (X i)‖ ≤ w i)
    (h : ChartBound (K := K) X w f s) : ‖ev f‖ ≤ s := by
  induction h with
  | scalar a => simp
  | gen i => exact hx i
  | add _ _ ih jh =>
    rw [map_add]
    exact (ultra _ _).trans (max_le_max ih jh)
  | mul _ _ ih jh =>
    rw [map_mul, norm_mul]
    exact mul_le_mul ih jh (norm_nonneg _) ((norm_nonneg _).trans ih)
  | enlarge _ h ih => exact ih.trans h

/-- L905. An invariant derivation only needs a bound on the generators. -/
theorem chartBound_deriv (D : R →+ R)
    (constants : ∀ a : K, D (algebraMap K R a) = 0)
    (leibniz : ∀ a b, D (a * b) = D a * b + a * D b)
    (hb : 0 ≤ B) (dx : ∀ i, ChartBound (K := K) X w (D (X i)) (w i * B))
    (h : ChartBound (K := K) X w f s) :
    ChartBound (K := K) X w (D f) (s * B) := by
  induction h with
  | scalar a =>
    rw [constants]
    have zero : ChartBound (K := K) X w (0 : R) 0 := by
      simpa using (ChartBound.scalar (X := X) (w := w) (0 : K))
    exact zero.enlarge (mul_nonneg (norm_nonneg _) hb)
  | gen i => exact dx i
  | add _ _ ih jh =>
    rw [map_add]
    exact (ih.add jh).enlarge (max_le
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hb)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hb))
  | mul hf hg ih jh =>
    rw [leibniz]
    apply ((ih.mul hg).add (hf.mul jh)).enlarge
    apply max_le
    · exact le_of_eq (mul_right_comm _ _ _)
    · exact le_of_eq (mul_assoc _ _ _).symm
  | enlarge _ h ih => exact ih.enlarge (mul_le_mul_of_nonneg_right h hb)

theorem chartBound_iterate (D : R →+ R)
    (constants : ∀ a : K, D (algebraMap K R a) = 0)
    (leibniz : ∀ a b, D (a * b) = D a * b + a * D b)
    (hb : 0 ≤ B) (dx : ∀ i, ChartBound (K := K) X w (D (X i)) (w i * B))
    (h : ChartBound (K := K) X w f s) (n : ℕ) :
    ChartBound (K := K) X w (D^[n] f) (s * B ^ n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ, ← mul_assoc]
    exact chartBound_deriv D constants leibniz hb dx ih

theorem dividedChartGrowth (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (ev : R →ₐ[K] K) (hx : ∀ i, ‖ev (X i)‖ ≤ w i)
    (D : R →+ R) (constants : ∀ a : K, D (algebraMap K R a) = 0)
    (leibniz : ∀ a b, D (a * b) = D a * b + a * D b)
    (hb : 0 ≤ B) (dx : ∀ i, ChartBound (K := K) X w (D (X i)) (w i * B))
    (h : ChartBound (K := K) X w f s)
    {F : ℝ} (fac : ∀ n : ℕ, ‖(n.factorial : K)⁻¹‖ ≤ F ^ n) (n : ℕ) :
    ‖ev (D^[n] f) * (n.factorial : K)⁻¹‖ ≤ s * (B * F) ^ n := by
  have hd := chartBound_eval ultra ev hx (chartBound_iterate D constants leibniz hb dx h n)
  rw [norm_mul, mul_pow, ← mul_assoc]
  exact mul_le_mul hd (fac n) (norm_nonneg _) ((norm_nonneg _).trans hd)

/-- All chart evaluations satisfying the generator bounds share the
convergence radius, independently of the chosen point. -/
theorem dividedChartSummable [CompleteSpace K]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (ev : R →ₐ[K] K) (hx : ∀ i, ‖ev (X i)‖ ≤ w i)
    (D : R →+ R) (constants : ∀ a : K, D (algebraMap K R a) = 0)
    (leibniz : ∀ a b, D (a * b) = D a * b + a * D b)
    (hb : 0 ≤ B) (dx : ∀ i, ChartBound (K := K) X w (D (X i)) (w i * B))
    (h : ChartBound (K := K) X w f s)
    {F δ : ℝ} (hF : 0 ≤ F) (fac : ∀ n : ℕ, ‖(n.factorial : K)⁻¹‖ ≤ F ^ n)
    (z : K) (hz : ‖z‖ < δ) (radius : B * F * δ ≤ 1) :
    Summable (fun n : ℕ => ev (D^[n] f) * (n.factorial : K)⁻¹ * z ^ n) := by
  exact degreeSeriesSummable (fun n => ev (D^[n] f) * (n.factorial : K)⁻¹)
    z (mul_nonneg hb hF) le_rfl hz radius
    (dividedChartGrowth ultra ev hx D constants leibniz hb dx h fac)
    (chartBound_nonneg (fun i => (norm_nonneg _).trans (hx i)) h)

end Q484.Local
