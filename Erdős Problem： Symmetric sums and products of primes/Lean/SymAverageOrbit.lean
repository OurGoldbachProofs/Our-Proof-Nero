import SymAverageWindow
import SymAverageCorrelation
open MeasureTheory Filter Topology
namespace Sym.Average
variable {K L : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [T2Space K] [CompactSpace K] [SecondCountableTopology K]
 [AddCommGroup L] [TopologicalSpace L] [IsTopologicalAddGroup L] [T2Space L] [CompactSpace L] [SecondCountableTopology L]
 [MeasurableSpace K] [BorelSpace K]
theorem orbit_average (a : K) (b : L) (hd : DenseRange fun n : ℤ => n • a)
    (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure] :
    ∃ (J : AddSubgroup (K × L)) (_ : CompactSpace J) 
      (_ : MeasurableSpace J) (_ : BorelSpace J) (ν : Measure J) 
      (_ : IsProbabilityMeasure ν) (_ : ν.IsAddHaarMeasure),
      (J : Set (K × L)) = closure (Set.range fun n : ℤ => n • (a,b)) ∧
      ∀ (χ : L → ℝ), Continuous χ → ∀ (u v w : K → ℝ), Measurable u → Measurable v → Measurable w →
      ∀ B : ℝ, (∀ x, ‖u x‖ ≤ B) → (∀ x, ‖v x‖ ≤ B) → (∀ x, ‖w x‖ ≤ B) →
      Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.range N, χ (n • b) *
        ∫ y, u (y - n • a) * v y * w (y + n • a) ∂μ) atTop
        (𝓝 (∫ p : J, χ p.val.2 * ∫ y, u (y - p.val.1) * v y * w (y + p.val.1) ∂μ ∂ν)) := by
  obtain ⟨J,inst,c,ce,dense,_⟩ := joint a b hd
  have : SecondCountableTopology J := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  letI : MeasurableSpace J := borel J
  letI : BorelSpace J := ⟨rfl⟩
  obtain ⟨ν,hν,haar⟩ := haar_prob (K:=J)
  refine ⟨J,inst,inferInstance,inferInstance,ν,hν,haar,?_,?_⟩
  · apply Set.Subset.antisymm
    · intro x hx
      have e := dense (⟨x,hx⟩ : J)
      rw [closure_subtype,← Set.range_comp] at e
      have eq : Subtype.val ∘ (fun n : ℤ => n • c) = (fun n : ℤ => n • (a,b)) := by
        rw [← ce]; rfl
      rw [eq] at e
      exact e
    · refine closure_minimal ?_ (isCompact_iff_compactSpace.mpr inst).isClosed
      rintro _ ⟨n,rfl⟩
      exact J.zsmul_mem (ce ▸ c.property) n
  intro χ hc u v w hu hv hw B bu bv bw
  have cf := correlation_continuous μ hu hv hw bu bv bw
  have cg := (hc.comp (show Continuous (fun j : J => j.val.2) from continuous_subtype_val.snd)).mul
    (cf.comp continuous_subtype_val.fst)
  have avg := rotation_average ν c dense _ cg
  have e : ∀ n : ℕ, (n • c).val = (n • a, n • b) := by
    intro n
    change n • c.val = _
    rw [ce]; rfl
  simpa only [Pi.mul_apply,Function.comp_apply,e] using avg
#print axioms orbit_average
end Sym.Average
