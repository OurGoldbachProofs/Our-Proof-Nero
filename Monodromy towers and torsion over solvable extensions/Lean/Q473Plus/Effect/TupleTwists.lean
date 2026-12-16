import Q473Plus.Effect.TupleCover
namespace Q473Plus.Effect
variable {k S J X Ω : Type} [Field k] [Field S] [Algebra k S] [Field Ω] [Algebra k Ω]
    (A : J → Subalgebra k S) (h t : J → Sˣ)
    (i : X → J) (ev : ∀ x, A (i x) →ₐ[k] Ω)

theorem tuple_twists
    (clear : ∀ j, ∃ b : ℕ, ∀ q, ((t j : S) / (h j : S)^b) *
      ((h q : S)^b / (t q : S)) ∈ A q) :
    ∀ x, ∃ f : S × (∀ j, A j), tupleEval A (i x) (ev x) f ≠ 0 ∧
      1 ∈ Ideal.span (algebraMap _ (Localization.Away f) ''
        (⋃ b : ℕ, (tupleSpace A h t (b,-1) : Set (S × (∀ j, A j))))) := by
  apply local_unit_cover (fun b => tupleSpace A h t (b,-1)) (fun x => tupleEval A (i x) (ev x))
  intro x
  obtain ⟨b,hb⟩ := clear (i x)
  let s : S := (t (i x) : S) / (h (i x) : S)^b
  have mem : s ∈ chartSpace A h t (b,-1) := by
    intro q
    simpa [s,chartFactor,div_eq_mul_inv] using hb q
  let v := tupleMap A h t (b,-1) ⟨s,mem⟩
  refine ⟨v,?_,b,v,⟨⟨s,mem⟩,rfl⟩,IsLocalization.Away.algebraMap_isUnit v⟩
  have e : chartTuple A h t (b,-1) ⟨s,mem⟩ (i x) = 1 := by
    apply Subtype.ext
    change s * chartFactor h t (b,-1) (i x) = 1
    simp [s,chartFactor,div_eq_mul_inv,mul_assoc]
  change ev x (chartTuple A h t (b,-1) ⟨s,mem⟩ (i x)) ≠ 0
  rw [e,map_one]
  exact one_ne_zero
end Q473Plus.Effect
