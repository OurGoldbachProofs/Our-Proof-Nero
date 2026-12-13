import Mathlib
open MeasureTheory Set
open scoped ENNReal symmDiff
namespace Multiples
variable {S V : Set ℝ}

theorem diff_bound {c : ℝ} (hs : MeasurableSet S) (hv : MeasurableSet V)
    (fs : volume S ≠ ∞) (fv : volume V ≠ ∞) (hc : volume.real V = c)
    (le : volume.real S ≤ c)
    (bound : volume.real (S \ V) ≤ 2099 * (c - volume.real S)) :
    volume.real (S ∆ V) ≤ 4200 * (c - volume.real S) := by
  have h₁ : volume.real (S \ V) + volume.real (S ∩ V) = volume.real S := by
    rw [← measureReal_union (by exact Set.disjoint_left.mpr fun _ hx hy => hx.2 hy.2)
      (hs.inter hv) (measure_ne_top_of_subset sdiff_subset fs)
      (measure_ne_top_of_subset inter_subset_left fs)]
    congr 1
    ext x
    simp only [mem_union,mem_sdiff,mem_inter_iff]
    tauto
  have h₂ : volume.real (V \ S) + volume.real (S ∩ V) = volume.real V := by
    rw [← measureReal_union (by exact Set.disjoint_left.mpr fun _ hx hy => hx.2 hy.1)
      (hs.inter hv) (measure_ne_top_of_subset sdiff_subset fv)
      (measure_ne_top_of_subset inter_subset_left fs)]
    congr 1
    ext x
    simp only [mem_union,mem_sdiff,mem_inter_iff]
    tauto
  change volume.real ((S \ V) ∪ (V \ S)) ≤ _
  rw [measureReal_union (show Disjoint (S \ V) (V \ S) from Set.disjoint_left.mpr fun _ hx hy => hx.2 hy.1)
    (hv.diff hs) (measure_ne_top_of_subset sdiff_subset fs)
    (measure_ne_top_of_subset sdiff_subset fv)]
  linarith

theorem diff_unique (_hs : MeasurableSet S) (_hv : MeasurableSet V)
    (fs : volume S ≠ ∞) (fv : volume V ≠ ∞)
    (eq : volume.real V = volume.real S)
    (bound : volume.real (S ∆ V) ≤ 4200 * (volume.real V - volume.real S)) :
    S =ᵐ[volume] V := by
  have fin : volume (S ∆ V) ≠ ∞ := measure_ne_top_of_subset
    (show S ∆ V ⊆ S ∪ V from by intro x hx; simp only [Set.mem_symmDiff,mem_union] at *; tauto)
    (measure_union_lt_top fs.lt_top fv.lt_top).ne
  have zero : volume (S ∆ V) = 0 := by
    apply (ENNReal.toReal_eq_zero_iff _).mp (show volume.real (S ∆ V) = 0 by
      linarith [measureReal_nonneg (μ := volume) (s := S ∆ V)]) |>.resolve_right fin
  exact ae_eq_set.mpr ⟨measure_mono_null (fun _ h => Or.inl h) zero,
    measure_mono_null (fun _ h => Or.inr h) zero⟩

#print axioms diff_bound
#print axioms diff_unique
end Multiples
