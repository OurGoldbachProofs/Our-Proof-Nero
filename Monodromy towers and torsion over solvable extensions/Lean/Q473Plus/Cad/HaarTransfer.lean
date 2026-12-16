import Q473Plus.Cad.Haar
import Q473Plus.Cad.ChartInterior

open MeasureTheory Set

namespace Q473Plus.Cad

variable {k G : Type*} [NontriviallyNormedField k] [MeasurableSpace k] [BorelSpace k]
  [SecondCountableTopology k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]

theorem haar_chart_interior (μ : Measure G) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] (ν : Measure k) [NullSingletonClass ν] [SigmaFinite ν]
    {n : ℕ} [Measure.IsAddLeftInvariant (Measure.pi (fun _ : Fin n => ν))]
    (Q : Set (Fin n → k)) (hq : IsCompact Q)
    (hp : Measure.pi (fun _ : Fin n => ν) Q ≠ 0)
    (φ : (Fin n → k) → G) (hm : Measurable φ) (hc : ContinuousOn φ Q)
    (ho : ∀ W ⊆ Q, IsOpen W → IsOpen (φ '' W))
    (Z : Set G) (hz : IsClosed Z) (hpos : μ Z ≠ 0)
    {ι : G → Type*} (U : ∀ g, ι g → Set (Fin n → k)) (hu : ∀ g i, IsOpen (U g i))
    (hcover : ∀ g, Q ∩ {x | φ x * g ∈ Z} ⊆ ⋃ i, U g i)
    (c : ∀ g, ι g → (Fin n → k)) (B : ∀ g, ι g → Set k)
    (hs : ∀ g i, Set.SurjOn (fun t => c g i + t) (polyBox (B g i) n) (U g i))
    {J : ∀ g, ι g → Type*} (f : ∀ g i, J g i → (Fin n → k) → k)
    (ha : ∀ g i j, discSlices (B g i) n (f g i j))
    (hv : ∀ g i j, MeasurableSet (polyBox (B g i) n ∩ {x | f g i j x = 0}))
    (he : ∀ g i x, x ∈ polyBox (B g i) n →
      (c g i + x ∈ Q ∩ {y | φ y * g ∈ Z} ↔ ∀ j, f g i j x = 0)) :
    (interior Z).Nonempty := by
  let m := Measure.pi (fun _ : Fin n => ν)
  obtain ⟨g, hg⟩ := chart_translate_positive μ (m.restrict Q) (by simpa using hp)
    (measure_preimage_mul μ) φ hm Z hz.measurableSet hpos
  let E := Q ∩ {x | φ x * g ∈ Z}
  have hcont : ContinuousOn (fun x => φ x * g) Q := hc.mul continuousOn_const
  have hE : IsCompact E := hq.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed hq.isClosed hz) inter_subset_left
  have hne : m E ≠ 0 := by
    have hme : MeasurableSet {x | φ x * g ∈ Z} :=
      hz.measurableSet.preimage (show Measurable (fun x => φ x * g) from hm.mul measurable_const)
    rw [Measure.restrict_apply hme] at hg
    rw [inter_comm] at hg
    exact hg
  have ht : (interior E).Nonempty := by
    refine analytic_chart_interior ν m E hE (U g) (hu g) (hcover g) (fun _ => n)
      (B g) (fun i t => c g i + t) (hs g) ?_ (f g) (ha g) (hv g) (he g) hne
    intro i S _ hS
    have heq : (fun t => c g i + t) '' S = (fun t => -c g i + t) ⁻¹' S := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
      · exact fun h => ⟨_, h, add_neg_cancel_left _ _⟩
    rw [heq, measure_preimage_add]
    exact hS
  have hopen := (Homeomorph.mulRight g).isOpenMap _
    (ho (interior E) (interior_subset.trans inter_subset_left) isOpen_interior)
  refine ((ht.image φ).image (Homeomorph.mulRight g)).mono (interior_maximal ?_ hopen)
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact (interior_subset hx).2

end Q473Plus.Cad
