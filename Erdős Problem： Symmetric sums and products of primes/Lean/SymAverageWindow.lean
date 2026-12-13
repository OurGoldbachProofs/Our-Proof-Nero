import SymAverageJoint
import SymMidpointProjection
import SymAverageRotation
open MeasureTheory Filter Topology
namespace Sym.Average
variable {K L : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [T2Space K] [CompactSpace K] [SecondCountableTopology K]
 [AddCommGroup L] [TopologicalSpace L] [IsTopologicalAddGroup L] [T2Space L] [CompactSpace L] [SecondCountableTopology L]
theorem zero_window (a : K) (b : L) (hd : DenseRange fun n : ℤ => n • a)
    (χ : L → ℝ) (hc : Continuous χ) (hn : ∀ x, 0 ≤ χ x) (hp : 0 < χ 0) :
    ∃ W ∈ 𝓝 (0:K), ∀ f : K → ℝ, Continuous f → (∀ h, 0 ≤ f h) →
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.range N, χ (n • b) * f (n • a)) atTop (𝓝 0) →
    ∀ h ∈ W, f h = 0 := by
  obtain ⟨J,inst,c,ce,dense,surj⟩ := joint a b hd
  have : SecondCountableTopology J := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  letI : MeasurableSpace J := borel J
  letI : BorelSpace J := ⟨rfl⟩
  obtain ⟨μ,hμ,haar⟩ := haar_prob (K:=J)
  let π₁ := (AddMonoidHom.fst K L).comp J.subtype
  let π₂ := (AddMonoidHom.snd K L).comp J.subtype
  have c₁ : Continuous π₁ := continuous_subtype_val.fst
  have c₂ : Continuous π₂ := continuous_subtype_val.snd
  have h := (Midpoint.open_projection π₁ c₁ surj).image_mem_nhds (x:=0)
    (show {x | 0 < χ (π₂ x)} ∈ 𝓝 (0:J) from
      (isOpen_lt continuous_const (hc.comp c₂)).mem_nhds (by simpa using hp))
  rw [π₁.map_zero] at h
  refine ⟨_,h,?_⟩
  rintro f cf nf lim _ ⟨x,hx,rfl⟩
  let g := fun y : J => χ (π₂ y) * f (π₁ y)
  have cg : Continuous g := (hc.comp c₂).mul (cf.comp c₁)
  have pos : 0 ≤ g := fun y => mul_nonneg (hn _) (nf _)
  have eq : (∫ y, g y ∂μ) = 0 := by
    have avg := rotation_average μ c dense g cg
    have e1 : π₁ c = a := congrArg Prod.fst ce
    have e2 : π₂ c = b := congrArg Prod.snd ce
    simp only [g,map_nsmul,e1,e2] at avg
    exact tendsto_nhds_unique avg lim
  have ae := (integral_eq_zero_iff_of_nonneg pos (cg.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))).mp eq
  have zero : g = 0 := (Continuous.ae_eq_iff_eq μ cg continuous_zero).mp ae
  exact (mul_eq_zero.mp (show χ (π₂ x) * f (π₁ x) = 0 from congrFun zero x)).resolve_left
    (ne_of_gt hx)
#print axioms zero_window
end Sym.Average
