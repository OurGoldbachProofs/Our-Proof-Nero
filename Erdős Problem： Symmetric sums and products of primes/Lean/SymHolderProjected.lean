import SymHolderPlateauBase
open MeasureTheory MeasureTheory.Measure Set
namespace SymHolder

private theorem common {H : Type*} [MeasurableSpace H] (ν : Measure H) [IsProbabilityMeasure ν]
    {U V W : Set H} (mu : MeasurableSet U) (mv : MeasurableSet V) (mw : MeasurableSet W)
    (hu : 0.98 ≤ ν.real U) (hv : 0.98 ≤ ν.real V) (hw : 0.98 ≤ ν.real W)
    {P : H → Prop} (hp : ∀ᵐ x ∂ν, P x) :
    ∃ t, t ∈ U ∧ t ∈ V ∧ t ∈ W ∧ P t := by
  by_contra h
  have inc : (univ : Set H) ≤ᵐ[ν] Uᶜ ∪ Vᶜ ∪ Wᶜ := by
    filter_upwards [hp] with x hx _
    by_cases u : x ∈ U
    · by_cases v : x ∈ V
      · exact Or.inr (fun w => h ⟨x,u,v,w,hx⟩)
      · exact Or.inl (Or.inr v)
    · exact Or.inl (Or.inl u)
  have b : ν.real univ ≤ ν.real (Uᶜ ∪ Vᶜ ∪ Wᶜ) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae inc)
  have eq (X : Set H) (mx : MeasurableSet X) : ν.real Xᶜ + ν.real X = 1 := by
    rw [← measureReal_union disjoint_compl_left mx,compl_union_self]
    simp [Measure.real]
  rw [show ν.real univ = 1 by simp [Measure.real]] at b
  linarith [eq U mu,eq V mv,eq W mw,measureReal_union_le (μ := ν) Uᶜ Vᶜ,
    measureReal_union_le (μ := ν) (Uᶜ ∪ Vᶜ) Wᶜ]

variable {K T : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [CompactSpace K] [T2Space K]
  [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T] [T2Space T]
  [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]

theorem projected (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (π : K →+ T) (hc : Continuous π) [CompactSpace π.ker]
    (ν : Measure π.ker) [IsProbabilityMeasure ν] [ν.IsAddHaarMeasure]
    {S : Set K} {φ : K → ℝ} {A : Set π.range} {b : π.range → ℝ}
    (hs : MeasurableSet S) (hf : Measurable φ) (ha : MeasurableSet A) (hb : ContinuousOn b A)
    (plate : ∀ x, π.rangeRestrict x ∈ A →
        0.98 ≤ ν.real {h : π.ker | x + (h:K) ∈ S ∧ φ (x + (h:K)) = b (π.rangeRestrict x)})
    (h : K) (mid : ∀ᵐ x ∂μ, x ∈ S → x-h ∈ S → x+h ∈ S → φ (x-h)+φ (x+h) ≤ 2*φ x) :
    ∀ᵐ x ∂μ.map π.rangeRestrict, x ∈ A → x-π.rangeRestrict h ∈ A →
      x+π.rangeRestrict h ∈ A →
      b (x-π.rangeRestrict h)+b (x+π.rangeRestrict h) ≤ 2*b x := by
  have cp : Continuous π.rangeRestrict := hc.subtype_mk _
  let d := π.rangeRestrict h
  have mb : Measurable (A.indicator b) := by
    apply measurable_of_isClosed
    intro D hd
    obtain ⟨U,hu,eq⟩ := continuousOn_iff_isClosed.mp hb D hd
    have hm : MeasurableSet (b ⁻¹' D ∩ A) := by rw [eq]; exact hu.measurableSet.inter ha
    by_cases z : (0 : ℝ) ∈ D
    · convert hm.union ha.compl using 1
      ext x
      by_cases a : x ∈ A <;> simp [a,z]
    · convert hm using 1
      ext x
      by_cases a : x ∈ A <;> simp [a,z]
  suffices ∀ᵐ x ∂μ.map π.rangeRestrict, x ∈ A → x-d ∈ A → x+d ∈ A →
      A.indicator b (x-d)+A.indicator b (x+d) ≤ 2*A.indicator b x by
    filter_upwards [this] with x hx h1 h2 h3
    simpa only [d,indicator_of_mem h1,indicator_of_mem h2,indicator_of_mem h3] using hx h1 h2 h3
  apply (ae_map_iff cp.measurable.aemeasurable ?_).mpr
  · have m : MeasurableSet {x : K | x ∈ S → x-h ∈ S → x+h ∈ S →
        φ (x-h)+φ (x+h) ≤ 2*φ x} := by
      simp only [imp_iff_not_or]
      exact hs.compl.union ((hs.preimage (measurable_id.sub_const h)).compl.union
        ((hs.preimage (measurable_id.add_const h)).compl.union
        (measurableSet_le ((hf.comp (measurable_id.sub_const h)).add
          (hf.comp (measurable_id.add_const h))) (measurable_const.mul hf))))
    have ms (x : K) : MeasurableSet {t : π.ker |
        x + (t:K) ∈ S ∧ φ (x + (t:K)) = b (π.rangeRestrict x)} := by
      have mx : Measurable (fun t : π.ker => x + (t:K)) := by fun_prop
      exact (hs.preimage mx).inter (measurableSet_eq_fun (hf.comp mx) measurable_const)
    filter_upwards [fiber_ae (ν := ν) m mid] with x hx h1 h2 h3
    change π.rangeRestrict x - π.rangeRestrict h ∈ A at h2
    change π.rangeRestrict x + π.rangeRestrict h ∈ A at h3
    rw [← map_sub] at h2
    rw [← map_add] at h3
    obtain ⟨t,⟨u,eu⟩,⟨v,ev⟩,⟨w,ew⟩,ht⟩ := common ν (ms x) (ms (x-h)) (ms (x+h))
      (plate _ h1) (plate _ h2) (plate _ h3) hx
    rw [show x+(t:K)-h = x-h+(t:K) by abel,show x+(t:K)+h = x+h+(t:K) by abel] at ht
    have le := ht u v w
    rw [ev,ew,eu,map_add,map_sub] at le
    unfold d
    rw [indicator_of_mem h1,indicator_of_mem (show π.rangeRestrict x - π.rangeRestrict h ∈ A by
      rwa [← map_sub]),indicator_of_mem (show π.rangeRestrict x + π.rangeRestrict h ∈ A by
      rwa [← map_add])]
    exact le
  · simp only [imp_iff_not_or]
    exact ha.compl.union ((ha.preimage (measurable_id.sub_const d)).compl.union
      ((ha.preimage (measurable_id.add_const d)).compl.union
      (measurableSet_le ((mb.comp (measurable_id.sub_const d)).add
        (mb.comp (measurable_id.add_const d))) (measurable_const.mul mb))))

#print axioms projected
end SymHolder
