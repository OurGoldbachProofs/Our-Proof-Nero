import Q473Plus.Effect.CoordinateFrame
namespace Q473Plus.Effect.Coleman
open Q473.Polar
variable {X : Type*} [AddCommGroup X] {i n : ℕ}

theorem adapted_coordinates (E O : AddSubgroup X) (hle : O ≤ E)
    (Z : X →+ X) (hZ : ∀ x ∈ E, Z x ∈ E)
    (a : (Fin n → ℤ) ≃+ E) (b : (Fin (2*i) → ℤ) ≃+ O)
    (π : E →+ O) (hπ : ∀ x : O, π ⟨x.val,hle x.property⟩ = x)
    (φ : E →+ ℤ) (hφ : ∀ x : O, φ ⟨x.val,hle x.property⟩ = 0)
    (x₀ : O) (prim : φ ⟨Z x₀.val,hZ _ (hle x₀.property)⟩ = -1) :
    ∃ (D : IntersectionCoordinates i) (α : (Fin D.n → ℤ) →+ X)
      (β : (Fin (2*i) → ℤ) →+ X),
      Function.Injective α ∧ Function.Injective β ∧
      (∀ x, x ∈ E ↔ ∃ u, α u = x) ∧ (∀ x, x ∈ O ↔ ∃ u, β u = x) ∧
      (∀ x, α (D.j x) = β x) ∧ (∀ x, α (D.Z x) = Z (β x)) := by
  let j : O →+ E := O.subtype.codRestrict E (fun x => hle x.property)
  let z : O →+ E := (Z.comp O.subtype).codRestrict E (fun x => hZ _ (hle x.property))
  let D : IntersectionCoordinates i :=
    { n := n
      j := a.symm.toAddMonoidHom.comp (j.comp b.toAddMonoidHom)
      Z := a.symm.toAddMonoidHom.comp (z.comp b.toAddMonoidHom)
      π := b.symm.toAddMonoidHom.comp (π.comp a.toAddMonoidHom)
      retract := by
        intro y
        change b.symm (π (a (a.symm (j (b y))))) = y
        rw [a.apply_symm_apply, show π (j (b y)) = b y from hπ _, b.symm_apply_apply]
      φ := φ.comp a.toAddMonoidHom
      vanish := by
        intro y
        change φ (a (a.symm (j (b y)))) = 0
        rw [a.apply_symm_apply]
        exact hφ _
      x₀ := b.symm x₀
      primitive := by
        change φ (a (a.symm (z (b (b.symm x₀))))) = -1
        rw [a.apply_symm_apply, b.apply_symm_apply]
        exact prim }
  refine ⟨D,E.subtype.comp a.toAddMonoidHom,O.subtype.comp b.toAddMonoidHom,
    fun _ _ h => a.injective (Subtype.ext h),fun _ _ h => b.injective (Subtype.ext h),
    ?_,?_,?_,?_⟩
  · intro x
    constructor
    · intro hx
      exact ⟨a.symm ⟨x,hx⟩,congrArg Subtype.val (a.apply_symm_apply ⟨x,hx⟩)⟩
    · rintro ⟨u,rfl⟩
      exact (a u).property
  · intro x
    constructor
    · intro hx
      exact ⟨b.symm ⟨x,hx⟩,congrArg Subtype.val (b.apply_symm_apply ⟨x,hx⟩)⟩
    · rintro ⟨u,rfl⟩
      exact (b u).property
  · intro x
    exact congrArg Subtype.val (a.apply_symm_apply (j (b x)))
  · intro x
    exact congrArg Subtype.val (a.apply_symm_apply (z (b x)))

end Q473Plus.Effect.Coleman

