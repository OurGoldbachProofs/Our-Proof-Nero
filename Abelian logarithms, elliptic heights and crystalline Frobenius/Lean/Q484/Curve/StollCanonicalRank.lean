import Q484.Curve.StollDivisor

namespace Q484.Curve
open Module

theorem stollCanonicalRank {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {G U : Submodule k V} {H R : Submodule k W}
    (E : G ≃ₗ[k] H) (hU : U ≤ G) (hR : R ≤ H)
    (h : ∀ w : G, w.val ∈ U ↔ (E w).val ∈ R) :
    finrank k U = finrank k R := by
  let i := Submodule.inclusion hU
  let j := Submodule.inclusion hR
  have back (y : R) : (E.symm (j y)).val ∈ U := by
    rw [h,E.apply_symm_apply]
    exact y.property
  let e : U ≃ₗ[k] R :=
    { toFun := fun x => ⟨(E (i x)).val,(h (i x)).mp x.property⟩
      invFun := fun y => ⟨(E.symm (j y)).val,back y⟩
      left_inv := by
        intro x
        apply Subtype.ext
        exact congrArg (fun z : G => z.val) (E.symm_apply_apply (i x))
      right_inv := by
        intro y
        apply Subtype.ext
        exact congrArg (fun z : H => z.val) (E.apply_symm_apply (j y))
      map_add' := by
        intro x y
        apply Subtype.ext
        exact congrArg (fun z : H => z.val) (map_add E (i x) (i y))
      map_smul' := by
        intro a x
        apply Subtype.ext
        exact congrArg (fun z : H => z.val) (map_smul E a (i x)) }
  exact e.finrank_eq

theorem stollCanonicalDegree {X : Type*} (D : X → ℕ) (s : Finset X)
    (hs : ∀ x, x ∈ s ↔ D x ≠ 0) :
    ∃ d : X →₀ ℤ, (∀ x, d x = (D x : ℤ)) ∧ stollDegree d = ↑(∑ x ∈ s, D x) := by
  let d : X →₀ ℤ := ⟨s,fun x => (D x : ℤ),fun x => by simpa using hs x⟩
  refine ⟨d,fun _ => rfl,?_⟩
  rw [Nat.cast_sum]
  rfl

end Q484.Curve
