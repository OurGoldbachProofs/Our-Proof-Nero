import Q484.Tensor.ProbeFamily

namespace Q484.Tensor
open scoped Classical

/-- The four original values share one domain, one multiplicity and one loss. -/
theorem probe_four {X : Type} {I : Type*} (s : Finset X) (o : X) (d : X → X → ℝ)
    (admissible : Finset X → I → Prop) (m : I → X → X → ℝ)
    (Z E G J : I → ℝ) (CZ CE CG CJ M A L δ : ℝ) (hδ : 0 < δ)
    (short : ∀ t f, admissible t f → ∀ x ∈ t, ∀ y ∈ t, m f x y ≤ d x y)
    (restrict : ∀ t u, insert o s ⊆ t → t ⊆ u → ∀ f, admissible u f → admissible t f)
    (coarseZ : ∀ t, insert o s ⊆ t → ∀ f, admissible t f → Z f ≤ CZ)
    (coarseE : ∀ t, insert o s ⊆ t → ∀ f, admissible t f → E f ≤ CE)
    (coarseG : ∀ t, insert o s ⊆ t → ∀ f, admissible t f → G f ≤ CG)
    (coarseJ : ∀ t, insert o s ⊆ t → ∀ f, admissible t f → J f ≤ CJ)
    (flatZ : probeFlatLimit s o d admissible m Z M)
    (flatE : probeFlatLimit s o d admissible m E A)
    (flatG : probeFlatLimit s o d admissible m G A)
    (flatJ : probeFlatLimit s o d admissible m J L) :
    ∃ (t : Finset X) (n : ℕ), insert o s ⊆ t ∧
      ∀ f, admissible t f →
      let D := probeWeight t n d - probeWeight t n (m f)
      0 ≤ D ∧ Z f ≤ M + δ + D ∧ E f ≤ A + δ + D ∧
        G f ≤ A + δ + D ∧ J f ≤ L + δ + D := by
  obtain ⟨t, n, ht, h⟩ := probe_family (J := Fin 4) s o d admissible m
    ![Z,E,G,J] ![CZ,CE,CG,CJ] ![M,A,A,L] δ hδ short restrict
    (by
      intro j
      fin_cases j
      · exact coarseZ
      · exact coarseE
      · exact coarseG
      · exact coarseJ)
    (by
      intro j
      fin_cases j
      · exact flatZ
      · exact flatE
      · exact flatG
      · exact flatJ)
  refine ⟨t,n,ht,?_⟩
  intro f hf
  obtain ⟨hn, hv⟩ := h f hf
  exact ⟨hn, hv 0, hv 1, hv 2, hv 3⟩

end Q484.Tensor
