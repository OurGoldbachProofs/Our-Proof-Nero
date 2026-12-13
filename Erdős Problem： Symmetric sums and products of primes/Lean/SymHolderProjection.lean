import Mathlib

open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace SymHolder

variable {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [T2Space K] [SecondCountableTopology K]

theorem finite_torus_control (ι : K →+ (ℕ → AddCircle (1:ℝ)))
    (hc : Continuous ι) (hi : Function.Injective ι) {W : Set K} (hw : W ∈ 𝓝 (0 : K)) :
    ∃ m : ℕ, ∃ π : K →+ (Fin m → AddCircle (1:ℝ)), Continuous π ∧
      ∃ r : ℝ, 0 < r ∧ {x | dist (π x) 0 < r} ⊆ W := by
  obtain ⟨V,sub,op,hzero⟩ := mem_nhds_iff.mp hw
  let U (n : ℕ) : Set K := ⋃ i : Fin n, {x | 1 / ((n:ℝ)+1) < dist (ι x i.val) 0}
  have uo : ∀ n, IsOpen (U n) := fun n =>
    isOpen_iUnion fun i => isOpen_lt continuous_const
      (((continuous_apply i.val).comp hc).dist continuous_const)
  have um : Monotone U := by
    intro n m h x hx
    obtain ⟨i,hi'⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨⟨i.val,lt_of_lt_of_le i.isLt h⟩,?_⟩
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr h) (1:ℝ))) hi'
  have cv : Vᶜ ⊆ ⋃ n, U n := by
    intro x hx
    have ne : ι x ≠ 0 := by
      intro he
      have h : x = 0 := hi (he.trans (map_zero ι).symm)
      exact hx (h.symm ▸ hzero)
    obtain ⟨i,he⟩ := Function.ne_iff.mp ne
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (dist_pos.mpr he)
    refine mem_iUnion.mpr ⟨n+i+1,mem_iUnion.mpr ⟨⟨i,by omega⟩,?_⟩⟩
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr (show n ≤ n+i+1 by omega)) (1:ℝ))) hn
  obtain ⟨m,hm⟩ := op.isClosed_compl.isCompact.elim_directed_cover U uo cv um.directed_le
  let π : K →+ (Fin m → AddCircle (1:ℝ)) :=
    { toFun := fun x i => ι x i.val
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  refine ⟨m,π,continuous_pi fun i => (continuous_apply i.val).comp hc,
    1 / ((m:ℝ)+1),by positivity,?_⟩
  intro x hx
  apply sub
  by_contra hv
  obtain ⟨i,hi'⟩ := mem_iUnion.mp (hm hv)
  exact (not_lt.mpr (dist_le_pi_dist (π x) 0 i)) (lt_trans hx hi')
variable [MeasurableSpace K] [BorelSpace K]
theorem large_fibres (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (H : AddSubgroup K) (ν : Measure H) [IsProbabilityMeasure ν]
    {C U S : Set K} (hc : MeasurableSet C) (hu : MeasurableSet U)
    (cs : C ⊆ S) (h : ∀ x : K, ∀ y : H, x + (y:K) ∈ C → x ∈ U)
    (bound : 0.99 * μ.real U < μ.real C) :
    μ {x | 0.99 < ν.real {y : H | x + (y:K) ∈ S}} ≠ 0 := by
  intro neg
  let A := {p : K × H | p.1 + (p.2:K) ∈ C}
  have am : MeasurableSet A := hc.preimage
    (continuous_fst.add (continuous_subtype_val.comp continuous_snd)).measurable
  have eq : μ.prod ν A = μ C := by
    rw [Measure.prod_apply_symm am]
    have e : ∀ y : H, μ ((fun x => (x,y)) ⁻¹' A) = μ C :=
      fun y => (measurePreserving_add_right μ (y:K)).measure_preimage hc.nullMeasurableSet
    simp_rw [e]
    simp
  have le : μ.prod ν A ≤ ENNReal.ofReal 0.99 * μ U := by
    rw [Measure.prod_apply am, ← setLIntegral_const, ← lintegral_indicator hu]
    refine lintegral_mono_ae ?_
    have ae : ∀ᵐ x ∂μ, ¬ 0.99 < ν.real {y : H | x + (y:K) ∈ S} := by
      rw [ae_iff]
      simp only [not_not]; exact neg
    filter_upwards [ae] with x hx
    by_cases hu' : x ∈ U
    · rw [indicator_of_mem hu']
      rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
      exact ENNReal.ofReal_le_ofReal (le_trans
        (measureReal_mono (fun y hy => cs hy)) (not_lt.mp hx))
    · rw [indicator_of_notMem hu']
      have e : Prod.mk x ⁻¹' A = ∅ :=
        Set.eq_empty_of_forall_notMem fun y hy => hu' (h x y hy)
      simp [e]
  rw [eq] at le
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top μ U)) le
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 0.99)] at ht
  exact (not_lt.mpr ht) bound
theorem projection (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (ι : K →+ (ℕ → AddCircle (1:ℝ)))
    (hc : Continuous ι) (hi : Function.Injective ι) {S W : Set K}
    (hs : MeasurableSet S) (hp : μ S ≠ 0) (hw : W ∈ 𝓝 (0 : K)) :
    ∃ m : ℕ, ∃ π : K →+ (Fin m → AddCircle (1:ℝ)), Continuous π ∧
      ∃ r : ℝ, 0 < r ∧ {x | dist (π x) 0 < r} ⊆ W ∧
      ∀ ν : Measure π.ker, IsProbabilityMeasure ν → ν.IsAddHaarMeasure →
      μ {x | 0.99 < ν.real {h : π.ker | x + (h:K) ∈ S}} ≠ 0 := by
  obtain ⟨C,cs,cc,cp⟩ := hs.exists_isCompact_diff_lt (measure_ne_top μ S) hp
  have pos : μ C ≠ 0 := by
    intro h
    rw [measure_sdiff cs cc.measurableSet.nullMeasurableSet (measure_ne_top μ C), h, tsub_zero] at cp
    exact lt_irrefl _ cp
  have cr := ENNReal.toReal_pos pos (measure_ne_top μ C)
  have less : μ C < ENNReal.ofReal (μ.real C * 1.005) := by
    have eq : ENNReal.ofReal (μ.real C) = μ C := ENNReal.ofReal_toReal (measure_ne_top μ C)
    have cr' : 0 < μ.real C := cr
    exact lt_of_eq_of_lt eq.symm <| (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < μ.real C * 1.005)).mpr (by linarith)
  obtain ⟨U,cu,ou,bu⟩ := Set.exists_isOpen_lt_of_lt C _ less
  have bd : 0.99 * μ.real U < μ.real C := by
    have ur := (ENNReal.toReal_lt_toReal (measure_ne_top μ U) ENNReal.ofReal_ne_top).mpr bu
    rw [ENNReal.toReal_ofReal (by exact mul_nonneg ENNReal.toReal_nonneg (by norm_num) : 0 ≤ μ.real C * 1.005)] at ur
    simp only [measureReal_def] at *
    linarith
  obtain ⟨A,V,oa,ov,ca,zv,sub⟩ := generalized_tube_lemma cc (isCompact_singleton (x := (0:K)))
    (ou.preimage (continuous_fst.sub continuous_snd))
    (by rintro ⟨x,y⟩ ⟨hx,hy⟩; simp only [mem_singleton_iff] at hy; simpa [hy] using cu hx)
  obtain ⟨m,π,pc,r,rp,h⟩ := finite_torus_control ι hc hi
    (inter_mem hw (ov.mem_nhds (zv (mem_singleton (0:K)))))
  refine ⟨m,π,pc,r,rp,fun x hx => (h hx).1,?_⟩
  intro ν hv _
  refine large_fibres μ π.ker ν cc.measurableSet ou.measurableSet cs ?_ bd
  intro x y hy
  have hy' : (y:K) ∈ V := (h (show dist (π (y:K)) 0 < r by
    rw [show π (y:K) = 0 from y.property,dist_self]; exact rp)).2
  have ts : x + (y:K) - (y:K) ∈ U := sub (show (x + (y:K),(y:K)) ∈ A ×ˢ V from ⟨ca hy,hy'⟩)
  simpa using ts

theorem kernel_haar {m : ℕ} (π : K →+ (Fin m → AddCircle (1:ℝ))) (pc : Continuous π) :
    ∃ ν : Measure π.ker, IsProbabilityMeasure ν ∧ ν.IsAddHaarMeasure := by
  have closed : IsClosed (π.ker : Set K) := isClosed_eq pc continuous_const
  letI : CompactSpace π.ker := isCompact_iff_compactSpace.mp closed.isCompact
  let C : TopologicalSpace.PositiveCompacts π.ker := ⟨⟨univ,isCompact_univ⟩,by simp⟩
  exact ⟨Measure.addHaarMeasure C,⟨Measure.addHaarMeasure_self (K₀ := C)⟩,inferInstance⟩
#print axioms projection
#print axioms kernel_haar
end SymHolder
