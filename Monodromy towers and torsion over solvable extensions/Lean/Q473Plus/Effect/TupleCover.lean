import Q473Plus.Effect.TupleEvaluation
namespace Q473Plus.Effect
variable {k S J X Ω : Type} [Field k] [Field S] [Algebra k S] [Field Ω] [Algebra k Ω]
    (A : J → Subalgebra k S) (h t : J → Sˣ)
    (i : X → J) (ev : ∀ x, A (i x) →ₐ[k] Ω)

theorem tuple_coordinates {l : ℕ} (H : Fin l → S × (∀ j, A j))
    (mem : ∀ q, H q ∈ tupleSpace A h t (1,0))
    (pivot : ∀ j, ∃ q, (H q).1 = (↑(h j) : S)⁻¹) :
    ∀ x, ∃ q, tupleEval A (i x) (ev x) (H q) ≠ 0 := by
  intro x
  obtain ⟨q,hq⟩ := pivot (i x)
  refine ⟨q,?_⟩
  obtain ⟨s,hs⟩ := mem q
  rw [← hs] at hq ⊢
  change s.val = _ at hq
  have one : chartTuple A h t (1,0) s (i x) = 1 := by
    apply Subtype.ext
    change s.val * chartFactor h t (1,0) (i x) = 1
    simp [chartFactor,hq]
  change ev x (chartTuple A h t (1,0) s (i x)) ≠ 0
  rw [one,map_one]
  exact one_ne_zero
end Q473Plus.Effect
