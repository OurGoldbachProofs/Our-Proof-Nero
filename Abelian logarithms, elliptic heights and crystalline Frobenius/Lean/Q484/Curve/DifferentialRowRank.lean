import Q484.Curve.TangentForms

namespace Q484.Curve
open Module

theorem differential_row_rank {F K B P : Type*} [Field F] [Field K]
    [Algebra F K] [IsAlgClosed F] [CharZero K] (hk : Algebra.trdeg F K ≤ 1)
    (δ : Derivation F K K) (u : K) (hu : δ u = 1)
    (w : B → P → Module.Dual K (Derivation F K K)) :
    finrank K (Submodule.span K (Set.range (fun b p => w b p δ))) =
      finrank K (Submodule.span K (Set.range w)) := by
  let ev : (P → Module.Dual K (Derivation F K K)) →ₗ[K] (P → K) :=
    { toFun := fun v p => v p δ
      map_add' := by intro a b; rfl
      map_smul' := by intro c a; rfl }
  have hi : Function.Injective ev := by
    intro v v' h
    funext p
    exact formValue_injective hk δ u hu (congrFun h p)
  have he : (Submodule.span K (Set.range w)).map ev =
      Submodule.span K (Set.range (fun b p => w b p δ)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [← he]
  exact (Submodule.equivMapOfInjective ev hi _).finrank_eq.symm

end Q484.Curve
