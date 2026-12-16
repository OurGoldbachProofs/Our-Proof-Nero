import Mathlib

open MeasureTheory Set Filter

namespace Q473Plus.Cad

/-- Fubini induction step. A nonzero coefficient controls the exceptional
base points where the entire one-variable slice vanishes. -/
theorem slice_null {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (Z : Set (X × Y)) (hm : MeasurableSet Z)
    (E : Set X) (he : μ E = 0)
    (hs : ∀ x ∉ E, ν {y | (x, y) ∈ Z} = 0) :
    (μ.prod ν) Z = 0 := by
  rw [Measure.prod_apply hm]
  have h : (fun x => ν (Prod.mk x ⁻¹' Z)) =ᵐ[μ] (fun _ => 0) := by
    filter_upwards [show ∀ᵐ x ∂μ, x ∉ E from ae_iff.mpr (by simpa using he)] with x hx
    exact hs x hx
  rw [lintegral_congr_ae h, lintegral_zero]

/-- For a compact set locally given by simultaneous equations, positivity
forces a chart on which all its equations vanish identically. -/
theorem interior_of_chart_equations {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) (Z : Set X) (hz : IsCompact Z)
    {ι : Type*} (U : ι → Set X) (ho : ∀ i, IsOpen (U i))
    (hcover : Z ⊆ ⋃ i, U i)
    {J : ι → Type*} (V : ∀ i, J i → Set X)
    (heq : ∀ i x, x ∈ U i → (x ∈ Z ↔ ∀ j, x ∈ V i j))
    (hd : ∀ i j, U i ⊆ V i j ∨ μ (U i ∩ V i j) = 0)
    (hpos : μ Z ≠ 0) : (interior Z).Nonempty := by
  classical
  obtain ⟨s, hs⟩ := hz.elim_finite_subcover U ho hcover
  by_contra h
  apply hpos
  have hzero (i : ι) : μ (U i ∩ Z) = 0 := by
    by_cases hi : (U i ∩ Z).Nonempty
    · obtain ⟨x, hx, _⟩ := hi
      by_cases hall : ∀ j, U i ⊆ V i j
      · have hsub : U i ⊆ Z := fun y hy => (heq i y hy).2 fun j => hall j hy
        exact False.elim (h ⟨x, interior_maximal hsub (ho i) hx⟩)
      obtain ⟨j, hj⟩ := not_forall.mp hall
      have hsub : U i ∩ Z ⊆ U i ∩ V i j :=
        fun y hy => ⟨hy.1, (heq i y hy.1).1 hy.2 j⟩
      exact measure_mono_null hsub ((hd i j).resolve_left hj)
    · rw [Set.not_nonempty_iff_eq_empty.mp hi, measure_empty]
  have hsub : Z ⊆ ⋃ i : ↥s, U i.val ∩ Z := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hmem, hu⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, hmem⟩, hu, hx⟩
  exact measure_mono_null hsub (measure_iUnion_null (fun i => hzero i.val))

end Q473Plus.Cad
