import Mathlib
open MeasureTheory Filter Topology
namespace Sym.Average
variable {K L : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [T2Space K] [CompactSpace K] [SecondCountableTopology K]
 [AddCommGroup L] [TopologicalSpace L] [IsTopologicalAddGroup L] [T2Space L] [CompactSpace L] [SecondCountableTopology L]
theorem joint (a : K) (b : L) (hd : DenseRange fun n : ℤ => n • a) :
    ∃ (J : AddSubgroup (K × L)) (_ : CompactSpace J) (c : J),
      c.val = (a,b) ∧ DenseRange (fun n : ℤ => n • c) ∧ Function.Surjective (fun j : J => j.val.1) := by
  let J := (AddSubgroup.zmultiples (a,b)).topologicalClosure
  have hc : IsClosed (J : Set (K × L)) := AddSubgroup.isClosed_topologicalClosure _
  letI : CompactSpace J := isCompact_iff_compactSpace.mp hc.isCompact
  let c : J := ⟨(a,b),subset_closure (AddSubgroup.mem_zmultiples _)⟩
  refine ⟨J,inferInstance,c,rfl,?_,?_⟩
  · intro x
    rw [closure_subtype]
    have e : Subtype.val '' Set.range (fun n : ℤ => n • c) = (AddSubgroup.zmultiples (a,b) : Set (K × L)) := by
      rw [← Set.range_comp,AddSubgroup.coe_zmultiples]
      rfl
    rw [e]
    exact x.property
  · have closed := (isCompact_range (show Continuous fun j : J => j.val.1 from continuous_subtype_val.fst)).isClosed
    intro x
    exact closed.closure_subset (closure_mono (s := Set.range (fun n : ℤ => n • a))
      (by rintro _ ⟨n,rfl⟩; exact ⟨n • c,rfl⟩) (hd x))
theorem haar_prob [MeasurableSpace K] [BorelSpace K] :
    ∃ μ : Measure K, IsProbabilityMeasure μ ∧ μ.IsAddHaarMeasure := by
  let U : TopologicalSpace.PositiveCompacts K := ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
  exact ⟨Measure.addHaarMeasure U,⟨Measure.addHaarMeasure_self (K₀:=U)⟩,inferInstance⟩
end Sym.Average
