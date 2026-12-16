import Q473Plus.Cad.Analytic

open MeasureTheory Set

namespace Q473Plus.Cad

variable {k : Type*} [NontriviallyNormedField k] [MeasurableSpace k]

noncomputable def splitDisc (n : ℕ) :
    (Fin (n + 1) → k) ≃ᵐ k × (Fin n → k) :=
  MeasurableEquiv.piFinSuccAbove (fun _ => k) 0

noncomputable def polyBox (B : Set k) : (n : ℕ) → Set (Fin n → k)
  | 0 => Set.univ
  | n + 1 => splitDisc n ⁻¹' (B ×ˢ polyBox B n)

/-- Convergence on a common disc in each coordinate, with all other
coordinates fixed in the box. -/
def discSlices (B : Set k) : (n : ℕ) → ((Fin n → k) → k) → Prop
  | 0, _ => True
  | n + 1, f =>
    (∀ y ∈ polyBox B n, ∀ x ∈ B,
      ∃ (p : FormalMultilinearSeries k k k) (r : ENNReal),
        HasFPowerSeriesOnBall (fun t => f ((splitDisc n).symm (t, y))) p x r ∧
          B ⊆ Metric.eball x r) ∧
    ∀ x ∈ B, discSlices B n (fun y => f ((splitDisc n).symm (x, y)))

theorem poly_zero_null [SecondCountableTopology k]
    (μ : Measure k) [NullSingletonClass μ] [SigmaFinite μ] (B : Set k)
    (n : ℕ) (f : (Fin n → k) → k) (hf : discSlices B n f)
    (hm : MeasurableSet (polyBox B n ∩ {x | f x = 0}))
    (u : Fin n → k) (hu : u ∈ polyBox B n) (hne : f u ≠ 0) :
    (Measure.pi (fun _ : Fin n => μ)) (polyBox B n ∩ {x | f x = 0}) = 0 := by
  induction n with
  | zero =>
    have he : polyBox B 0 ∩ {x | f x = 0} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      exact hne ((congrArg f (Subsingleton.elim u x)).trans hx.2)
    rw [he, measure_empty]
  | succ n ih =>
    let e : (Fin (n + 1) → k) ≃ᵐ k × (Fin n → k) := splitDisc n
    have hp : MeasurePreserving e.symm (μ.prod (Measure.pi (fun _ : Fin n => μ)))
        (Measure.pi (fun _ : Fin (n + 1) => μ)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    have hb : (e u).1 ∈ B ∧ (e u).2 ∈ polyBox B n := hu
    have hn : f (e.symm ((e u).1, (e u).2)) ≠ 0 := by simpa using hne
    let Z := e.symm ⁻¹' (polyBox B (n + 1) ∩ {x | f x = 0})
    have hz : MeasurableSet Z := hm.preimage e.symm.measurable
    have hz' (x : k) (y : Fin n → k) :
        (x, y) ∈ Z ↔ (x ∈ B ∧ y ∈ polyBox B n) ∧ f (e.symm (x, y)) = 0 := by
      change (e (e.symm (x,y)) ∈ B ×ˢ polyBox B n ∧ _) ↔ _
      rw [e.apply_symm_apply]
      rfl
    rw [← hp.measure_preimage hm.nullMeasurableSet]
    refine slice_null μ (Measure.pi (fun _ : Fin n => μ)) Z hz
      (B ∩ {x | f (e.symm (x, (e u).2)) = 0}) ?_ ?_
    · exact disc_zero_null μ B _ (hf.1 _ hb.2) _ hb.1 hn
    · intro x hx
      by_cases h : x ∈ B
      · have he : {y | (x, y) ∈ Z} = polyBox B n ∩ {y | f (e.symm (x,y)) = 0} := by
          ext y
          simp [hz', h]
        rw [he]
        apply ih _ (hf.2 x h) _ (e u).2 hb.2 (fun hzero => hx ⟨h, hzero⟩)
        rw [← he]
        exact hz.preimage measurable_prodMk_left
      · have he : {y | (x, y) ∈ Z} = ∅ := by
          ext y
          simp [hz', h]
        rw [he, measure_empty]

end Q473Plus.Cad
