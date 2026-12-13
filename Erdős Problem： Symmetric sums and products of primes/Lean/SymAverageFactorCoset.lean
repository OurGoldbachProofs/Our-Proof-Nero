import SymAverageFactorDense
import SymAverageFactorHaar
open MeasureTheory Filter Topology
namespace Sym.Average
variable {Ω A : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [CompactSpace A]
  [T2Space A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]

theorem coset_factor {T : Ω → Ω} (hT : Ergodic T μ)
    {z : Ω → A} {a : A} (hz : Measurable z) (h : ∀ᵐ x ∂μ, z (T x) = z x + a) :
    ∃ (K : AddSubgroup A) (_ : CompactSpace K) (α : K) (w : Ω → K) (b : A),
      DenseRange (fun n : ℤ => n • α) ∧ Measurable w ∧
      (∀ᵐ x ∂μ, w (T x) = w x + α) ∧ Measure.IsAddHaarMeasure (μ.map w) ∧
      (∀ᵐ x ∂μ, z x = b + (w x).val) := by
  classical
  let K := (AddSubgroup.zmultiples a).topologicalClosure
  have closed : IsClosed (K : Set A) := AddSubgroup.isClosed_topologicalClosure _
  letI : IsClosed (K : Set A) := closed
  letI : CompactSpace K := isCompact_iff_compactSpace.mp closed.isCompact
  have : SecondCountableTopology K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨α,ha,hd⟩ := dense_generator a
  letI : MeasurableSpace (A ⧸ K) := borel _
  letI : BorelSpace (A ⧸ K) := ⟨rfl⟩
  let q := QuotientAddGroup.mk' K
  have cq : Continuous q := continuous_quotient_mk'
  have qa : q a = 0 := (QuotientAddGroup.eq_zero_iff a).mpr (ha ▸ α.property)
  obtain ⟨y,hy⟩ := hT.ae_eq_const_of_ae_eq_comp₀
    (cq.measurable.comp hz).aemeasurable.nullMeasurable (by
      filter_upwards [h] with x hx
      simp [Function.comp_apply,hx,map_add,qa])
  obtain ⟨x₀,h₀⟩ := hy.exists
  let b := z x₀
  have mem : ∀ᵐ x ∂μ, -b + z x ∈ K := by
    filter_upwards [hy] with x hx
    exact QuotientAddGroup.eq.mp (h₀.trans hx.symm)
  let d := fun x => -b + z x
  let s := d ⁻¹' (K : Set A)
  have md : Measurable d := measurable_const.add hz
  have ms : MeasurableSet s := md closed.measurableSet
  let w : Ω → K := fun x => ⟨s.indicator d x,by
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]; exact hx
    · rw [Set.indicator_of_notMem hx]; exact K.zero_mem⟩
  have mw : Measurable w := (md.indicator ms).subtype_mk
  have eq : ∀ᵐ x ∂μ, (w x).val = -b + z x := by
    filter_upwards [mem] with x hx
    exact Set.indicator_of_mem (show x ∈ s from hx) d
  have step : ∀ᵐ x ∂μ, w (T x) = w x + α := by
    filter_upwards [eq,h,hT.toMeasurePreserving.quasiMeasurePreserving.ae eq] with x hx ht he
    apply Subtype.ext
    change (w (T x)).val = (w x).val + α.val
    rw [he,ht,hx,ha,add_assoc]
  refine ⟨K,inferInstance,α,w,b,hd,mw,step,invariant_haar hT.toMeasurePreserving mw step hd,?_⟩
  filter_upwards [eq] with x hx
  rw [hx,← add_assoc,add_neg_cancel,zero_add]
#print axioms coset_factor
end Sym.Average
