import Q484.Mixed.ExplicitMulti


open Filter Topology Q484.Local
namespace Q484.Mixed
open Q484.AddGauss
noncomputable section

variable {K R G σ : Type} [NontriviallyNormedField K] [CompleteSpace K]
  [CommRing R] [Algebra K R] [AddCommGroup G] {d : ℕ}

def orderedGauss (F : (Fin d → K) → K) (r s : ℝ) (b : (Fin d → ℕ) → K) : Prop :=
  (∀ n, ‖b n‖ * r ^ (∑ i, n i) ≤ s) ∧
    ∀ z : Fin d → K, ‖z‖ ≤ r →
      Summable (fun n => ‖b n * ∏ i, z i ^ n i‖) ∧
      F z = ∑' n, b n * ∏ i, z i ^ n i

set_option maxHeartbeats 1500000 in
theorem ordered_gauss_of_axes (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [Fintype σ]
    (X : σ → R) (w : σ → ℝ) (hw : ∀ i, 0 < w i)
    (gen : Function.Surjective (MvPolynomial.aeval (R := K) X))
    (S : G → Prop) (ev : G → R → K)
    (bound : ∀ y, S y → ∀ f s, ChartBound (K := K) X w f s → ‖ev y f‖ ≤ s)
    (e : (Fin d → K) → G)
    (ha : ∀ᶠ z in 𝓝 (0 : Fin d → K), e z = ∑ i, e (Pi.single i (z i)))
    (D : Fin d → R →+ R)
    (constants : ∀ i (a : K), D i (algebraMap K R a) = 0)
    (leibniz : ∀ i a b, D i (a*b) = D i a * b + a * D i b)
    (axes : ∀ i, ∀ᶠ z : K in 𝓝 0, ∀ y, S y →
      S (y + e (Pi.single i z)) ∧ ∀ f, ev (y + e (Pi.single i z)) f =
        ∑' n : ℕ, ev y (algebraMap K R (n.factorial : K)⁻¹ * (D i)^[n] f) * z ^ n) :
    ∃ r : ℝ, 0 < r ∧ ∀ y, S y →
      (∀ z, ‖z‖ ≤ r → S (y + e z)) ∧
      ∀ i, orderedGauss (fun z => ev (y + e z) (X i)) r (w i)
        (fun m => ev y (orderedDeriv
          (fun j (a : ℕ) f => algebraMap K R (a.factorial : K)⁻¹ * (D j)^[a] f) m (X i))) := by
  obtain ⟨δ, hδ, op⟩ := operatorRadius p X w hw gen D constants leibniz
  obtain ⟨u, hu, hu'⟩ := Metric.eventually_nhds_iff.mp (eventually_all.mpr axes)
  obtain ⟨v, hv, hv'⟩ := Metric.eventually_nhds_iff.mp ha
  let r := min δ (min u v) / 2
  have hr : 0 < r := half_pos (lt_min hδ (lt_min hu hv))
  have hl : r < min δ (min u v) := half_lt_self (lt_min hδ (lt_min hu hv))
  have hδ' := hl.trans_le (min_le_left _ _)
  have hu'' := (hl.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hv'' := (hl.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  let a := fun i (z : K) => e (Pi.single i z)
  let B := fun i (n : ℕ) f => algebraMap K R (n.factorial : K)⁻¹ * (D i)^[n] f
  have run (y : G) (hy : S y) (f : R) (s : ℝ) (hf : ChartBound (K := K) X w f s) :
      (∀ z, ‖z‖ ≤ r → S (y + e z)) ∧ orderedGauss (fun z => ev (y + e z) f) r s (fun m => ev y (orderedDeriv B m f)) := by
    let q := min δ u
    have hq := lt_min hδ hu
    have hrq : r < q := lt_min hδ' hu''
    have step : ∀ i y, S y → ∀ z : K, ‖z‖ < q →
        S (y + a i z) ∧ ∀ f, ev (y + a i z) f = ∑' n, ev y (B i n f) * z ^ n := by
      intro i x hx z hz
      have hus : dist z 0 < u := by rw [dist_zero_right]; exact hz.trans_le (min_le_right _ _)
      exact hu' hus i x hx
    have op' (i : Fin d) (n : ℕ) (g : R) (t : ℝ) (ht : ChartBound (K := K) X w g t) :
        ChartBound (K := K) X w (B i n g) (t * (q⁻¹)^n) := by
      apply (op i n g t ht).enlarge
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hδ.le)
        (by simpa only [one_div] using one_div_le_one_div_of_le hq (min_le_left δ u)) n)
        (chartBound_nonneg (fun j => (hw j).le) ht)
    obtain ⟨hb,hz⟩ := explicit_multi hq S ev bound a B op' step y hy f s hf
    have eq (z : Fin d → K) (h : ‖z‖ ≤ r) : e z = ∑ i, a i (z i) := by
      have hd : dist z 0 < v := by rw [dist_zero_right]; exact h.trans_lt hv''
      exact hv' hd
    refine ⟨fun z h => ?_, fun n => ?_, fun z h => ?_⟩
    · rw [eq z h]
      exact (hz z (h.trans_lt hrq)).1
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrq.le _)
        (norm_nonneg _)).trans (hb n)
    · refine ⟨summable_norm_series (fun m => ev y (orderedDeriv B m f)) hq hb z (h.trans_lt hrq), ?_⟩
      change ev (y + e z) f = _
      rw [eq z h]
      exact (hz z (h.trans_lt hrq)).2
  exact ⟨r,hr,fun y hy => ⟨(run y hy _ _ (.scalar 0)).1,
    fun i => (run y hy _ _ (.gen i)).2⟩⟩

end
end Q484.Mixed





