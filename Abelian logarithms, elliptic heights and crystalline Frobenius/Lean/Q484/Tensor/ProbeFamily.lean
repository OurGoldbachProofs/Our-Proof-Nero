import Q484.Tensor.ProbeTest
import Q484.Tensor.ProbeMerge

namespace Q484.Tensor
open scoped Classical
noncomputable section

variable {X J : Type} {I : Type*} [Fintype J] [Nonempty J]

/-- A single finite set of binary probes for all the tests. The predicate on
the image restricts to smaller domains without changing the measured values. -/
theorem probe_family (s : Finset X) (o : X) (d : X → X → ℝ)
    (admissible : Finset X → I → Prop) (m : I → X → X → ℝ)
    (value : J → I → ℝ) (C b : J → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (short : ∀ t f, admissible t f → ∀ x ∈ t, ∀ y ∈ t, m f x y ≤ d x y)
    (restrict : ∀ t u, insert o s ⊆ t → t ⊆ u → ∀ f, admissible u f → admissible t f)
    (coarse : ∀ j t, insert o s ⊆ t → ∀ f, admissible t f → value j f ≤ C j)
    (flat : ∀ j, probeFlatLimit s o d admissible m (value j) (b j)) :
    ∃ (t : Finset X) (n : ℕ), insert o s ⊆ t ∧
      ∀ f, admissible t f →
      let D := probeWeight t n d - probeWeight t n (m f)
      0 ≤ D ∧ ∀ j, value j f ≤ b j + δ + D := by
  choose u v hu hv using fun j =>
    probe_test s o d admissible m (value j) (C j) (b j) (b j + δ)
      (lt_add_of_pos_right _ hδ) short (coarse j) (flat j)
  obtain ⟨t,n,h⟩ := probe_merge Finset.univ u v
  obtain ⟨j₀⟩ := ‹Nonempty J›
  refine ⟨t,n,(hu j₀).trans (h j₀ (Finset.mem_univ _)).1,?_⟩
  intro f hf D
  refine ⟨sub_nonneg.mpr (probe_gap t n d (m f) (short _ _ hf)).1,?_⟩
  intro j
  obtain ⟨hsub,_,hloss⟩ := h j (Finset.mem_univ _)
  have htest := hv j f (restrict _ _ (hu j) hsub _ hf)
  unfold D
  linarith only [htest, hloss d (m f) (short _ _ hf)]

end
end Q484.Tensor
