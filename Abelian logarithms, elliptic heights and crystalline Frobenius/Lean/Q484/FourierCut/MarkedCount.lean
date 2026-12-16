import Q484.Tubes.AnalyticCount

namespace Q484.FourierCut
open Q484.Tubes MeasureTheory Filter Topology Metric

set_option maxHeartbeats 1200000

theorem marked_count {n : ℕ} (f : (Fin (n+1) → ℝ) → ℝ)
    (hne : ∃ x, f x ≠ 0)
    (hloc : ∀ x, ∃ (m : (Fin (n+1) → ℝ) → ℝ) (h : (Fin (n+1) → ℂ) → ℂ),
      ContDiffAt ℝ 1 m x ∧ 0 < m x ∧ AnalyticAt ℂ h (complexify x) ∧
      ∀ᶠ y in 𝓝 x, f y = m y * ‖h (complexify y)‖)
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (N : ℕ) (R η : ℝ), 0 < N → 1 ≤ R →
      η ≤ (R ^ c)⁻¹ → 1 / (N : ℝ) ≤ η →
      ∀ (G : Type) (e : G ≃ (Fin (n+1) → Fin N)) (s : Finset G),
      (∀ i ∈ s, ∃ y, dist (fun k => (e i k).val / (N : ℝ)) y ≤ η ∧ f y ≤ η) →
      s.card ≤ ⌊K * (R ^ A)⁻¹ * (N : ℝ)^(n+1)⌋₊ := by
  have hg : ∀ x, ¬ f =ᶠ[𝓝 x] 0 := by
    apply nonzero_germ f _ hne
    intro x
    obtain ⟨m,h,hm,hp,ha,he⟩ := hloc x
    exact ⟨m, h ∘ complexify, analytic_real_labels (x := x) (h := h) ha,
      (hm.continuousAt.eventually (lt_mem_nhds hp)).and he⟩
  obtain ⟨L,hL⟩ := lipschitzOn_factor_norm (isCompact_closedBall 0 3) f (fun x _ => by
    obtain ⟨m,h,hm,_,ha,he⟩ := hloc x
    exact ⟨m,h ∘ complexify,hm,(analytic_real_labels (x := x) (h := h) ha).contDiffAt,he⟩)
  obtain ⟨g,hl,heq⟩ := hL.extend_real
  have boxes : ∀ y ∈ Set.Icc (fun _ : Fin (n+1) => -(0:ℝ)) (fun _ => 1+0),
      ∃ chart : RealBox (Measure.pi (fun _ : Fin (n+1) => (volume : Measure ℝ)))
        (Fin n → ℝ) g, y ∈ interior chart.domain := by
    intro y hy
    have hy' : dist y 0 ≤ 1 := by
      apply (dist_pi_le_iff zero_le_one).mpr
      intro k
      rw [Pi.zero_apply, Real.dist_eq, sub_zero, abs_le]
      have h1 := hy.1 k
      have h2 := hy.2 k
      constructor <;> linarith
    have eq : g =ᶠ[𝓝 y] f := by
      filter_upwards [isOpen_ball.mem_nhds (show y ∈ ball 0 3 from
        mem_ball.mpr (by linarith))] with z hz
      exact (heq (ball_subset_closedBall hz)).symm
    obtain ⟨m,h,hm,hp,ha,he⟩ := hloc y
    exact real_analytic_box g hl.continuous.measurable y h ha
      (fun hz => hg y (eq.symm.trans hz)) m hm.continuousAt hp (eq.trans he)
  obtain ⟨c,K,hc,hK,h⟩ := real_uniform_phase g 0 L 1 A L.coe_nonneg zero_le_one hA
    (fun x y => (le_abs_self (g x - g y)).trans (by
      rw [← Real.dist_eq]; exact hl.dist_le_mul x y)) boxes
  refine ⟨c,K,hc,hK,?_⟩
  intro N R η hN hR he hm G e s hs
  refine shift_count hN s (h N R η hN hR he hm 0 (by simp) G e s ?_)
  intro i hi
  obtain ⟨y,hy,hf⟩ := hs i hi
  let x : Fin (n+1) → ℝ := fun k => (e i k).val / (N : ℝ)
  have hx : dist x 0 ≤ 1 := by
    apply (dist_pi_le_iff zero_le_one).mpr
    intro k
    rw [Pi.zero_apply, Real.dist_eq, sub_zero]
    simp only [x, abs_of_nonneg (by positivity : 0 ≤ ((e i k).val : ℝ) / N)]
    exact (div_le_one (by positivity : (0:ℝ) < N)).mpr
      (by exact_mod_cast (e i k).isLt.le)
  have ht : η ≤ 1 := he.trans (inv_le_one_of_one_le₀ (Real.one_le_rpow hR hc.le))
  have hy' : y ∈ closedBall 0 3 := by
    change dist x y ≤ η at hy
    apply mem_closedBall.mpr
    linarith [dist_triangle y x 0, dist_comm x y]
  exact ⟨y, by simpa using hy, (heq hy').symm.trans_le hf⟩

end Q484.FourierCut
