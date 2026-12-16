import Q473Plus.Cad.Polydisc

open MeasureTheory Set

namespace Q473Plus.Cad

/-- A compact set locally cut out by analytic equations on polydiscs
has interior whenever its measure is positive. Each chart must transport
null sets to null sets, but need not preserve the measure itself. -/
theorem analytic_chart_interior {k X ι : Type*} [NontriviallyNormedField k]
    [MeasurableSpace k] [SecondCountableTopology k]
    [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure k) [NullSingletonClass μ] [SigmaFinite μ]
    (ν : Measure X) (Z : Set X) (hz : IsCompact Z)
    (U : ι → Set X) (ho : ∀ i, IsOpen (U i)) (hcover : Z ⊆ ⋃ i, U i)
    (n : ι → ℕ) (B : ι → Set k) (chart : ∀ i, (Fin (n i) → k) → X)
    (hs : ∀ i, Set.SurjOn (chart i) (polyBox (B i) (n i)) (U i))
    (hn : ∀ i, ∀ S ⊆ polyBox (B i) (n i),
      Measure.pi (fun _ : Fin (n i) => μ) S = 0 → ν (chart i '' S) = 0)
    {J : ι → Type*} (f : ∀ i, J i → (Fin (n i) → k) → k)
    (ha : ∀ i j, discSlices (B i) (n i) (f i j))
    (hm : ∀ i j, MeasurableSet (polyBox (B i) (n i) ∩ {x | f i j x = 0}))
    (he : ∀ i x, x ∈ polyBox (B i) (n i) → (chart i x ∈ Z ↔ ∀ j, f i j x = 0))
    (hpos : ν Z ≠ 0) : (interior Z).Nonempty := by
  classical
  obtain ⟨s, hs'⟩ := hz.elim_finite_subcover U ho hcover
  by_contra h
  apply hpos
  have hzero (i : ι) : ν (U i ∩ Z) = 0 := by
    by_cases hi : (U i).Nonempty
    · have hw : ∃ x ∈ polyBox (B i) (n i), ∃ j, f i j x ≠ 0 := by
        by_contra! hh
        have hsub : U i ⊆ Z := by
          intro z hz'
          obtain ⟨x, hx, rfl⟩ := hs i hz'
          exact (he i x hx).2 (hh x hx)
        exact h (hi.mono (interior_maximal hsub (ho i)))
      obtain ⟨x, hx, j, hj⟩ := hw
      have hsub : U i ∩ Z ⊆ chart i '' (polyBox (B i) (n i) ∩ {z | f i j z = 0}) := by
        rintro z ⟨hu, hz'⟩
        obtain ⟨y, hy, rfl⟩ := hs i hu
        exact ⟨y, ⟨hy, (he i y hy).1 hz' j⟩, rfl⟩
      exact measure_mono_null hsub (hn i _ inter_subset_left
        (poly_zero_null μ (B i) (n i) (f i j) (ha i j) (hm i j) x hx hj))
    · rw [Set.not_nonempty_iff_eq_empty.mp hi, empty_inter, measure_empty]
  have hsub : Z ⊆ ⋃ i : ↥s, U i.val ∩ Z := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs' hx)
    obtain ⟨hmem, hu⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, hmem⟩, hu, hx⟩
  exact measure_mono_null hsub (measure_iUnion_null (fun i => hzero i.val))

end Q473Plus.Cad
