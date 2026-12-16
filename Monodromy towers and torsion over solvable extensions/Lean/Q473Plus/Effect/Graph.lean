import Q473Plus.Effect.ChartDescent

namespace Q473Plus.Effect.Atlas
open MvPolynomial

variable {k Ω ι α β : Type*} [Field k] [Field Ω] [Algebra k Ω]
  [IsAlgClosed Ω] [CharZero k] [Finite ι]

private theorem descend_closed {F : Type*} [Field F] [CharZero F] [Algebra F Ω]
    (equations : Set (MvPolynomial ι F)) (output : β → ι)
    (x : ι → Ω) (hx : ∀ p ∈ equations, aeval x p = 0)
    (unique : ∀ z : ι → Ω, (∀ p ∈ equations, aeval z p = 0) →
      z ∘ output = x ∘ output) :
    ∀ i, x (output i) ∈ Set.range (algebraMap F Ω) :=
  descend_equations (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] Ω)
    equations output x hx unique

/-- Freeze the source coordinates in the equations of a branch by
adjoining equations X_i - x_i. Witness coordinates remain free. -/
theorem graph_projection (eqs : Set (MvPolynomial ι k)) (w : ι → Ω)
    (hw : ∀ p ∈ eqs, aeval w p = 0) (source : α → ι) (target : β → ι)
    (unique : ∀ z : ι → Ω, (∀ p ∈ eqs, aeval z p = 0) →
      z ∘ source = w ∘ source → z ∘ target = w ∘ target) :
    ∀ i, w (target i) ∈ Set.range
      (algebraMap (IntermediateField.adjoin k (Set.range (w ∘ source))) Ω) := by
  let F := IntermediateField.adjoin k (Set.range (w ∘ source))

  let fixed : α → F := fun i =>
    ⟨w (source i), IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have compat (z : ι → Ω) (p : MvPolynomial ι k) :
      aeval z (map (algebraMap k F) p) = aeval z p := by
    induction p using MvPolynomial.induction_on with
    | C a => rw [map_C, aeval_C, aeval_C, ← IsScalarTower.algebraMap_apply k F Ω]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, map_X, aeval_X, hp]
  let equations : Set (MvPolynomial ι F) :=
    map (algebraMap k F) '' eqs ∪ Set.range (fun i => X (source i) - C (fixed i))
  apply descend_closed equations target w
  · rintro _ (⟨p,hp,rfl⟩ | ⟨i,rfl⟩)
    · exact (compat w p).trans (hw p hp)
    · rw [map_sub, aeval_X, aeval_C, sub_eq_zero]
      rfl
  · intro z hz
    apply unique z
    · intro p hp
      exact (compat z p).symm.trans (hz _ (Or.inl ⟨p,hp,rfl⟩))
    · funext i
      have he := hz (X (source i) - C (fixed i)) (Or.inr ⟨i,rfl⟩)
      rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at he
      exact he

theorem graph_fields_eq (eqs : Set (MvPolynomial ι k)) (w : ι → Ω)
    (hw : ∀ p ∈ eqs, aeval w p = 0) (source : α → ι) (target : β → ι)
    (bij : ∀ z : ι → Ω, (∀ p ∈ eqs, aeval z p = 0) →
      (z ∘ source = w ∘ source ↔ z ∘ target = w ∘ target)) :
    IntermediateField.adjoin k (Set.range (w ∘ source)) =
      IntermediateField.adjoin k (Set.range (w ∘ target)) :=
  generated_fields_eq _ _
    (graph_projection eqs w hw target source (fun z hz => (bij z hz).mpr))
    (graph_projection eqs w hw source target (fun z hz => (bij z hz).mp))

end Q473Plus.Effect.Atlas

