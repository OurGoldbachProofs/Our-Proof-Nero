import Q484.Tubes.RealGrid

namespace Q484.FourierCut
open MeasureTheory Filter Topology Q484.Tubes
open scoped ENNReal

set_option maxHeartbeats 1200000

theorem family_uniform_count {d : ℕ} {X : Type*} [MeasurableSpace X]
    (f : ℝ → (Fin d → ℝ) → ℝ) (L A : ℝ) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hlip : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x y, f t x - f t y ≤ L * dist x y)
    (localBox : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : Fin d → ℝ) 1,
      ∃ U ∈ 𝓝 a, ∃ V ∈ 𝓝 y, ∃ (C unit : ℝ) (ord : ℕ), ∀ t ∈ U,
        ∃ b : RealBox (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))) X (f t),
          V ⊆ b.domain ∧ b.cost ≤ C ∧ b.unit = unit ∧ b.order = ord) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (N : ℕ) (R η : ℝ), 0 < N → 1 ≤ R →
      η ≤ (R ^ c)⁻¹ → 1 / (N : ℝ) ≤ η →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (G : Type) (e : G ≃ (Fin d → Fin N)) (s : Finset G),
        (∀ i ∈ s, f t (fun k => (e i k).val / (N : ℝ)) ≤ η) →
        s.card ≤ ⌊K * (R ^ A)⁻¹ * (N : ℝ)^d⌋₊ := by
  classical
  let P := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : Fin d → ℝ) 1
  have hP : IsCompact P := isCompact_Icc.prod isCompact_Icc
  choose U hU V hV C u m hbox using
    (fun i : ↥P => localBox i.val.1 i.property.1 i.val.2 i.property.2)
  have hpos (i : ↥P) : 0 ≤ C i ∧ 0 < u i ∧ 0 < m i := by
    obtain ⟨b, _, hb, hu, hm⟩ := hbox i i.val.1 (mem_of_mem_nhds (hU i))
    exact ⟨b.cost_nonneg.trans hb, hu ▸ b.unit_pos, hm ▸ b.pos⟩
  obtain ⟨s, hs⟩ := hP.elim_finite_subcover
    (fun i : ↥P => interior (U i) ×ˢ interior (V i))
    (fun _ => isOpen_interior.prod isOpen_interior)
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, mem_interior_iff_mem_nhds.mpr (hU ⟨y,hy⟩),
      mem_interior_iff_mem_nhds.mpr (hV ⟨y,hy⟩)⟩)
  obtain ⟨c,K,hc,hK,h⟩ := atlasDecay (Finset.univ : Finset ↥s)
    (fun i => C i.val) (fun i => 2 / u i.val) (fun _ => L) (fun _ => 0)
    (fun i => 2 * (m i.val : ℝ)) A hA (fun i _ => (hpos i.val).1)
    (fun i _ => div_nonneg (by norm_num) (hpos i.val).2.1.le)
    (fun _ _ => hL) (fun _ _ => le_rfl)
    (fun i _ => mul_pos (by norm_num) (by exact_mod_cast (hpos i.val).2.2))
  refine ⟨c,K,hc,hK,?_⟩
  intro N R η hn hr he hm t ht G e q hq
  have hwide : 0 < (R ^ c)⁻¹ := lt_of_lt_of_le (by positivity) (hm.trans he)
  refine shift_count hn q (le_trans ?_ (h R (N : ℝ) _ hr rfl (by positivity) (hm.trans he)))
  have hexp (w : ℝ) : 2 / (2 * w) = 1 / w := by
    rw [div_eq_mul_inv, mul_inv_rev, mul_left_comm, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
      mul_one, one_div]
  simp only [hexp, zero_mul, add_zero]
  let T := (R ^ c)⁻¹ + L * (1 / (N : ℝ))
  have hT : 0 < T := by unfold T; positivity
  have hterm (i : ↥s) : 0 ≤ C i.val * (2 / u i.val * T) ^ (1 / (m i.val : ℝ)) :=
    mul_nonneg (hpos i.val).1 (Real.rpow_nonneg
      (mul_nonneg (div_nonneg (by norm_num) (hpos i.val).2.1.le) hT.le) _)
  refine phase_fraction hn e 0 (f t) L 0 (R ^ c)⁻¹ hL (hlip t ht) q ?_
    _ (Finset.sum_nonneg (fun i _ => hterm i)) ?_
  · intro i hi
    exact ⟨fun k => (e i k).val / (N : ℝ), by simp, (hq i hi).trans he⟩
  let μ := Measure.pi (fun _ : Fin d => (volume : Measure ℝ))
  let S := fun i : ↥s => {y | t ∈ U i.val ∧ y ∈ V i.val ∧ f t y ≤ T}
  have sub : {x | x - (0 : Fin d → ℝ) ∈ Set.pi Set.univ
      (fun _ : Fin d => Set.Ico (0 : ℝ) 1)} ∩ {x | f t x ≤ T} ⊆ ⋃ i, S i := by
    intro y hy
    have hy' : y ∈ Set.pi Set.univ (fun _ : Fin d => Set.Ico (0 : ℝ) 1) := by
      simpa only [Set.mem_setOf_eq, sub_zero] using hy.1
    have hp : (t,y) ∈ P := ⟨ht, fun j => (hy' j trivial).1, fun j => (hy' j trivial).2.le⟩
    obtain ⟨i, hi, huv⟩ := Set.mem_iUnion₂.mp (hs hp)
    exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩, interior_subset huv.1, interior_subset huv.2, hy.2⟩
  simp only [add_zero]
  refine (measure_mono (μ := μ) sub).trans ((measure_iUnion_le S).trans ?_)
  rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun i _ => hterm i)]
  refine Finset.sum_le_sum ?_
  intro i _
  by_cases hi : t ∈ U i.val
  · obtain ⟨b,hb,hcost,hu,hord⟩ := hbox i.val t hi
    have hsub : S i ⊆ {y | f t y ≤ T} ∩ b.domain := fun _ hy => ⟨hy.2.2, hb hy.2.1⟩
    refine (measure_mono hsub).trans ((b.bound hT).trans ?_)
    rw [hu,hord]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcost
      (Real.rpow_nonneg (mul_nonneg (div_nonneg (by norm_num) (hpos i.val).2.1.le) hT.le) _))
  · simp [S, hi]

end Q484.FourierCut
