import SymHolderPlateauBase
open MeasureTheory MeasureTheory.Measure Set
namespace SymHolder

variable {K T : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [CompactSpace K] [T2Space K]
  [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T] [T2Space T]
  [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]

theorem back (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (π : K →+ T) (hc : Continuous π) [CompactSpace π.ker]
    (ν : Measure π.ker) [IsProbabilityMeasure ν] [ν.IsAddHaarMeasure]
    {S : Set K} {φ : K → ℝ} {A : Set π.range} {b : π.range → ℝ}
    (hs : MeasurableSet S) (hf : Measurable φ) (ha : MeasurableSet A) (hb : ContinuousOn b A)
    (plate : ∀ x, π.rangeRestrict x ∈ A →
        0.98 ≤ ν.real {h : π.ker | x + (h:K) ∈ S ∧ φ (x + (h:K)) = b (π.rangeRestrict x)})
    {B : Set π.range} (sub : B ⊆ A) (mB : MeasurableSet B)
    (positive : 0 < μ.map π.rangeRestrict B) :
    ∃ C : Set K, MeasurableSet C ∧ C ⊆ S ∧ 0 < μ C ∧
      ∀ x ∈ C, π.rangeRestrict x ∈ B ∧ φ x = b (π.rangeRestrict x) := by
  have cp : Continuous π.rangeRestrict := hc.subtype_mk _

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
  let C := S ∩ (π.rangeRestrict ⁻¹' B) ∩ {x | φ x = A.indicator b (π.rangeRestrict x)}
  have cm : MeasurableSet C := (hs.inter (mB.preimage cp.measurable)).inter
    (measurableSet_eq_fun hf (mb.comp cp.measurable))
  refine ⟨C,cm,fun _ hx => hx.1.1,?_,?_⟩
  · by_contra! h
    have out : ∀ᵐ x ∂μ, x ∉ C := by
      rw [ae_iff]
      simpa using (nonpos_iff_eq_zero.mp h)
    have fibers := fiber_ae (ν := ν) (Q := fun x => x ∉ C) cm.compl out
    rw [Measure.map_apply cp.measurable mB] at positive
    apply positive.ne'
    apply measure_mono_null _ (ae_iff.mp fibers)
    intro x hx
    change π.rangeRestrict x ∈ B at hx
    intro hnull
    have van : ν {t : π.ker | x + (t:K) ∈ S ∧ φ (x + (t:K)) = b (π.rangeRestrict x)} = 0 := by
      apply measure_mono_null _ (ae_iff.mp hnull)
      intro y hy
      have e : π.rangeRestrict (x + (y:K)) = π.rangeRestrict x := by
        apply Subtype.ext
        change π (x + (y:K)) = π x
        rw [map_add,show π (y:K) = 0 from y.property,add_zero]
      apply not_not.mpr
      refine ⟨⟨hy.1,show π.rangeRestrict (x + (y:K)) ∈ B from e.symm ▸ hx⟩,?_⟩
      rw [Set.mem_setOf_eq,e,indicator_of_mem (sub hx)]
      exact hy.2
    have big := plate x (sub hx)
    rw [measureReal_def,van] at big
    norm_num at big
  · intro x hx
    exact ⟨hx.1.2,hx.2.trans (indicator_of_mem (sub hx.1.2) _)⟩
#print axioms back
end SymHolder

