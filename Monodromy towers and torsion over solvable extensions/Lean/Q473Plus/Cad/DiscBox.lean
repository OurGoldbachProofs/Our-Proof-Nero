import Q473Plus.Cad.CoordinateSlices

open Set
open scoped NNReal ENNReal

namespace Q473Plus.Cad

variable {k : Type*} [NontriviallyNormedField k] [MeasurableSpace k]

theorem box_axes (B : Set k) (n : ℕ) (a : Fin n → k) :
    a ∈ polyBox B n ↔ ∀ i, a i ∈ B := by
  induction n with
  | zero => simp [polyBox]
  | succ n ih =>
    change ((splitDisc n a).1 ∈ B ∧ (splitDisc n a).2 ∈ polyBox B n) ↔ _
    rw [ih]
    have he := split_cons (splitDisc n a).1 (splitDisc n a).2
    rw [Prod.mk.eta, MeasurableEquiv.symm_apply_apply] at he
    conv_rhs => rw [he]
    simp [Fin.forall_fin_succ]

theorem box_eball (n : ℕ) (δ : ℝ≥0) (hδ : 0 < δ) :
    polyBox (Metric.eball (0 : k) δ) n = Metric.eball (0 : Fin n → k) δ := by
  ext a
  rw [box_axes]
  simp only [Metric.mem_eball, eDist_eq_eNorm_sub, sub_zero, eNorm_eq_nnNorm,
    ENNReal.coe_lt_coe]
  exact (pi_norm_lt_iff (x := a) (show (0 : ℝ) < δ from hδ)).symm

theorem zero_on_open_measurable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {U : Set E} (hu : IsOpen U) {f : E → k}
    (hf : ContinuousOn f U) : MeasurableSet (U ∩ {x | f x = 0}) := by
  have ho : IsOpen (U ∩ f ⁻¹' ({0} : Set k)ᶜ) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact Filter.inter_mem (hu.mem_nhds hx.1)
      ((hf.continuousAt (hu.mem_nhds hx.1)).preimage_mem_nhds
        ((show IsClosed ({0} : Set k) from isClosed_singleton).isOpen_compl.mem_nhds hx.2))
  have he : U ∩ {x | f x = 0} = U \ (U ∩ f ⁻¹' ({0} : Set k)ᶜ) := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_sdiff, mem_preimage, mem_compl_iff,
      mem_singleton_iff]
    tauto
  rw [he]
  exact hu.measurableSet.diff ho.measurableSet

end Q473Plus.Cad
