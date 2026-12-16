import Q484.FourierCut.Holomorphic

namespace Q484.FourierCut
open Filter Topology
noncomputable section
variable {d : ℕ}

private def hits (l : List (Fin d)) (j : Fin d) : ℕ :=
  (l.map fun i => if i = j then 1 else 0).sum

private theorem hits_multi (m : Fin d → ℕ) :
    hits ((List.ofFn fun i : Fin d => List.replicate (m i) i).flatten) = m := by
  funext j
  simp [hits, List.map_flatten, List.sum_flatten, List.map_ofFn,
    Function.comp_def, List.sum_ofFn, mul_ite]

private def term (b : (Fin d → ℕ) → ℂ) (l : List (Fin d)) (k : Fin d → ℕ)
    (z : Fin d → ℂ) : ℂ :=
  b k * ∏ j, (((k j).descFactorial (hits l j) : ℂ) * z j ^ (k j - hits l j))

private theorem term_deriv (b : (Fin d → ℕ) → ℂ) (l : List (Fin d)) (k : Fin d → ℕ)
    (z : Fin d → ℂ) (i : Fin d) (t : ℂ) :
    HasDerivAt (fun w : ℂ => term b l k (z + w • Pi.single i 1))
      (term b (i :: l) k (z + t • Pi.single i 1)) t := by
  let c := b k * ∏ j ∈ Finset.univ.erase i,
    (((k j).descFactorial (hits l j) : ℂ) * z j ^ (k j - hits l j))
  have he (w : ℂ) (L : List (Fin d)) (h : ∀ j, j ≠ i → hits L j = hits l j) :
      term b L k (z + w • Pi.single i 1) =
        c * (((k i).descFactorial (hits L i) : ℂ) * (z i + w) ^ (k i - hits L i)) := by
    unfold term c
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ← mul_assoc]
    congr 1
    · apply congrArg (b k * ·)
      apply Finset.prod_congr rfl
      intro j hj
      have hn := (Finset.mem_erase.mp hj).1
      simp [h j hn, Pi.single_eq_of_ne hn]
    · simp
  have he' : (fun w : ℂ => term b l k (z + w • Pi.single i 1)) =
      (fun w : ℂ => c * (((k i).descFactorial (hits l i) : ℂ) *
        (z i + w) ^ (k i - hits l i))) := funext fun w => he w l (fun _ _ => rfl)
  rw [he', he t (i :: l) (fun j hj => by simp [hits, Ne.symm hj])]
  have hh : hits (i :: l) i = hits l i + 1 := by simp [hits, add_comm]
  rw [hh, Nat.descFactorial_succ, Nat.cast_mul, ← Nat.sub_sub]
  convert ((((hasDerivAt_id' t).const_add (z i)).pow (k i - hits l i)).const_mul
    ((k i).descFactorial (hits l i) : ℂ)).const_mul c using 1
  ring

private theorem jet_major (b : (Fin d → ℕ) → ℂ) (v : Fin d → Fin d → ℂ)
    (x : Fin d → ℂ) {f : (Fin d → ℂ) → ℂ} (hf : AnalyticAt ℂ f x)
    (hb : ∀ᶠ z in 𝓝 (0 : Fin d → ℂ),
      HasSum (fun k => b k * ∏ j, z j ^ k j) (f (x + ∑ j, z j • v j)))
    (l : List (Fin d)) :
    ∃ r : ℝ, 0 < r ∧ ∃ B : (Fin d → ℕ) → ℝ, Summable B ∧
      ∀ z : Fin d → ℂ, ‖z‖ < r →
        HasSum (fun k => term b l k z) (holoWordDeriv v l f (x + ∑ j, z j • v j)) ∧
        ∀ k, ‖term b l k z‖ ≤ B k := by
  induction l with
  | nil =>
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp hb
    let w : Fin d → ℂ := fun _ => (r / 2 : ℝ)
    have hw : ‖w‖ ≤ r / 2 := by
      apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ r / 2)).mpr
      intro j
      simp [w, abs_of_pos hr]
    have hw' := h (y := w) (by rw [dist_zero_right]; linarith)
    refine ⟨r / 2, by positivity, _, hw'.summable.norm, fun z hz => ⟨?_, ?_⟩⟩
    · simpa [term, hits, holoWordDeriv] using h (y := z) (by rw [dist_zero_right]; linarith)
    · intro k
      simp only [term, hits, List.map_nil, List.sum_nil, Nat.descFactorial_zero, Nat.cast_one,
        one_mul, Nat.sub_zero, norm_mul, norm_prod, norm_pow]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Finset.prod_le_prod₀ (by intros; positivity)
      intro j _
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa [w, abs_of_pos hr] using (norm_le_pi_norm z j).trans hz.le
  | cons i l ih =>
    obtain ⟨r, hr, B, hs, h⟩ := ih
    let e : Fin d → ℂ := Pi.single i 1
    have he : ‖e‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro j
      by_cases hij : j = i
      · simp [e, hij]
      · simp [e, Pi.single_eq_of_ne hij]
    have ht : Tendsto (fun z : Fin d → ℂ => x + ∑ j, z j • v j) (𝓝 0) (𝓝 x) := by
      have hc : Continuous (fun z : Fin d → ℂ => x + ∑ j, z j • v j) := by fun_prop
      simpa using hc.tendsto 0
    obtain ⟨ρ, hρ, hA⟩ := Metric.eventually_nhds_iff.mp (ht.eventually hf.eventually_analyticAt)
    refine ⟨min ρ (r / 4), by positivity, _, hs.div_const (r / 4), ?_⟩
    intro z hz
    obtain ⟨hzρ, hzr⟩ := lt_min_iff.mp hz
    have hsmall (w : ℂ) (hw : ‖w‖ ≤ r / 2) : ‖z + w • e‖ < r := by
      have hwe : ‖w • e‖ ≤ ‖w‖ := by
        rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) he
      linarith [norm_add_le z (w • e)]
    have hm (k : Fin d → ℕ) (t : ℂ) (ht' : t ∈ Metric.ball (0 : ℂ) (r / 4)) :
        ‖term b (i :: l) k (z + t • e)‖ ≤ B k / (r / 4) := by
      have hd : Differentiable ℂ (fun w : ℂ => term b l k (z + w • e)) :=
        fun w => (term_deriv b l k z i w).differentiableAt
      rw [← (term_deriv b l k z i t).deriv]
      apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
        (by positivity : 0 < r / 4) hd.diffContOnCl
      intro w hw
      rw [Metric.mem_ball, dist_zero_right] at ht'
      rw [Metric.mem_sphere, dist_eq_norm] at hw
      apply (h _ (hsmall w ?_)).2
      linarith [norm_sub_norm_le w t]
    have hz0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (r / 4) := Metric.mem_ball_self (by positivity)
    have hm0 (k : Fin d → ℕ) : ‖term b (i :: l) k z‖ ≤ B k / (r / 4) := by
      simpa using hm k 0 hz0
    refine ⟨?_, hm0⟩
    have hd := hasDerivAt_tsum_of_isPreconnected
      (g := fun k (t : ℂ) => term b l k (z + t • e))
      (g' := fun k (t : ℂ) => term b (i :: l) k (z + t • e))
      (hs.div_const (r / 4)) Metric.isOpen_ball (convex_ball _ _).isPreconnected
      (fun k t _ => term_deriv b l k z i t) hm hz0
      (by simpa using (h z (by linarith)).1.summable) hz0
    let y := x + ∑ j, z j • v j
    have hy : AnalyticAt ℂ f y := hA (y := z) (by rwa [dist_zero_right])
    have heq : (fun t : ℂ => ∑' k, term b l k (z + t • e)) =ᶠ[𝓝 0]
        (fun t : ℂ => holoWordDeriv v l f (y + t • v i)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by positivity : 0 < r / 2)] with t ht'
      rw [Metric.mem_ball, dist_zero_right] at ht'
      rw [(h _ (hsmall t ht'.le)).1.tsum_eq]
      simp [y, e, Pi.single_apply, add_smul, Finset.sum_add_distrib, ite_smul, add_assoc]
    have hy' : HasDerivAt (fun t : ℂ => y + t • v i) (v i) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℂ)).smul_const (v i)).const_add y)
    have ht' := (analyticAt_holoWordDeriv v l hy).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hy' (by simp)
    have heq' := hd.deriv.symm.trans (heq.deriv_eq.trans ht'.deriv)
    simp only [zero_smul, add_zero] at heq'
    rw [holoWordDeriv, ← heq']
    exact ((hs.div_const (r / 4)).of_norm_bounded hm0).hasSum

theorem holoMultiDeriv_eq_coeff (b : (Fin d → ℕ) → ℂ) (v : Fin d → Fin d → ℂ)
    (x : Fin d → ℂ) {f : (Fin d → ℂ) → ℂ} (hf : AnalyticAt ℂ f x)
    (hb : ∀ᶠ z in 𝓝 (0 : Fin d → ℂ),
      HasSum (fun k => b k * ∏ j, z j ^ k j) (f (x + ∑ j, z j • v j)))
    (m : Fin d → ℕ) :
    holoMultiDeriv v m f x = b m * ∏ j, ((m j).factorial : ℂ) := by
  obtain ⟨r, hr, _, _, h⟩ := jet_major b v x hf hb
    ((List.ofFn fun i : Fin d => List.replicate (m i) i).flatten)
  have hs := (h 0 (by simpa)).1
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, term, hits_multi] at hs
  unfold holoMultiDeriv
  rw [← hs.tsum_eq, tsum_eq_single m]
  · simp [Nat.descFactorial_self]
  · intro k hk
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hk
    rw [Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · simp [Nat.descFactorial_of_lt hlt]
    · simp [zero_pow (Nat.sub_pos_of_lt hgt).ne']

end
end Q484.FourierCut
