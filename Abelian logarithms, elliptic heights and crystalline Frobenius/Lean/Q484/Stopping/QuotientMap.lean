import Mathlib

namespace Q484.Stopping

/-- The quotient by a chosen complement has coordinates indexed by a basis of W. -/
theorem complement_quotient_map {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (W C : Submodule K V) (h : IsCompl W C)
    (w : ℕ) (hw : Module.finrank K W = w) :
    ∃ f : V →+ (Fin w → K), Function.Surjective f ∧ ∀ v, f v = 0 ↔ v ∈ C := by
  have hd := Submodule.finrank_sup_add_finrank_inf_eq W C
  rw [h.sup_eq_top, h.inf_eq_bot, finrank_top, finrank_bot, add_zero, hw] at hd
  have he : Module.finrank K (V ⧸ C) = Module.finrank K (Fin w → K) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have hc := C.finrank_quotient_add_finrank
    omega
  let e := LinearEquiv.ofFinrankEq _ _ he
  refine ⟨(e.toLinearMap.comp C.mkQ).toAddMonoidHom,
    e.surjective.comp C.mkQ_surjective, ?_⟩
  intro v
  change e (C.mkQ v) = 0 ↔ v ∈ C
  rw [map_eq_zero_iff e e.injective]
  exact Submodule.Quotient.mk_eq_zero C

end Q484.Stopping
