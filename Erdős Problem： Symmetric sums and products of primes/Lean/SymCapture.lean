import SymCaptureBasic
open Filter Topology
open scoped Classical
namespace SymPrime

theorem logSquare : Tendsto (fun N : ℕ => (Real.log N)^2 / N) atTop (𝓝 0) := by
  have lim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,Real.exp_neg,Real.exp_log (show (0:ℝ)<n by positivity),div_eq_mul_inv]

theorem productIdentity (k i : ℕ) :
    productDifference k i = p k * sumDifference k i +
      ((p k:ℝ) - p (k-i)) * ((p (k+i):ℝ) - p k) := by
  unfold productDifference sumDifference
  ring

theorem sample_id {N k i : ℕ} (hn : 0 < Real.log N) :
    sumDifference k i = -(sample N k i + sample N k (-(i:ℤ))) * Real.log N ∧
    productDifference k i = p k * sumDifference k i -
      (Real.log N)^2 * (sample N k i * sample N k (-(i:ℤ))) ∧
    (p (k+i):ℝ) - p k = sample N k i * Real.log N := by
  rw [productIdentity]
  simp only [sample,show ((k:ℤ) + ↑i).toNat = k+i by omega,
    show ((k:ℤ) + -(i:ℤ)).toNat = k-i by omega,sumDifference]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem capture {R : Set ℕ} {L : ℕ → ℕ} (hl : Tendsto L atTop atTop)
    {ω : Ω} {i : ℕ} (hi : 0 < i) (hr : i ∈ R) {σ : ℝ}
    (h : 0 < (-σ) * (ω i + ω (-(i:ℤ)))) :
    localEvent {k | radius R L k σ i} ω := by
  let W : Set (Ω × ℝ × ℝ) := {x |
    0 < -σ * (x.1 i + x.1 (-(i:ℤ))) ∧
    0 < -σ * (x.1 i + x.1 (-(i:ℤ))) - σ * x.2.1 * (x.1 i * x.1 (-(i:ℤ))) ∧
    (x.1 i)^2 * x.2.2 < 1}
  have hw : IsOpen W := by
    simp only [W, Set.setOf_and]
    apply IsOpen.inter
    · apply isOpen_lt <;> fun_prop
    apply IsOpen.inter <;> apply isOpen_lt <;> fun_prop
  have hw' : W ∈ 𝓝 (ω, (0:ℝ), (0:ℝ)) := hw.mem_nhds (by simpa [W] using h)
  obtain ⟨U,hu,V,hv,sub⟩ := mem_nhds_prod_iff.mp hw'
  obtain ⟨A,ha,B,hb,sub'⟩ := mem_nhds_prod_iff.mp hv
  obtain ⟨a,pa,sa⟩ := Metric.mem_nhds_iff.mp ha
  obtain ⟨b,pb,sb⟩ := Metric.mem_nhds_iff.mp hb
  have loglim := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨n,large⟩ := eventually_atTop.1 (hl.eventually (eventually_ge_atTop i))
  refine ⟨U,hu,?_⟩
  filter_upwards [loglim.eventually (gt_mem_nhds pa),logSquare.eventually (gt_mem_nhds pb),
    eventually_ge_atTop n,eventually_gt_atTop i] with N la lb hn hiN
  intro k hk hu'
  have kn := (Finset.mem_Ico.mp hk).1
  have pn : (N:ℝ) ≤ p k := by exact_mod_cast kn.trans (p_ge k)
  have pos : 0 < (N:ℝ) := by exact_mod_cast hi.trans hiN
  have pk := pos.trans_le pn
  have lg := Real.log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N by omega))
  have ha' : Real.log N / p k ∈ A := by
    apply sa
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_left lg.le pos pn) la
  have hb' : (Real.log N)^2 / p k ∈ B := by
    apply sb
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_left (sq_nonneg _) pos pn) lb
  obtain ⟨s,t,u⟩ := sub (Set.mk_mem_prod hu' (sub' (Set.mk_mem_prod ha' hb')))
  obtain ⟨e,f,g⟩ := sample_id (k:=k) (i:=i) lg
  refine ⟨hr,hi,hiN.trans_le kn,large k (hn.trans kn),?_,?_,?_⟩
  · rw [g]
    apply Real.lt_sqrt_of_sq_lt
    rw [mul_pow]
    exact (div_lt_iff₀ pk).mp (by rw [mul_div_assoc] <;> exact u) |>.trans_le (by simp)
  · rw [e]
    convert mul_pos s lg using 1
    ring
  · rw [f,e]
    convert mul_pos t (mul_pos pk lg) using 1
    field_simp <;> ring
end SymPrime
