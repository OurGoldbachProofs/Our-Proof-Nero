import Mathlib

namespace Q484.Curve
open Module
open scoped TensorProduct
set_option maxHeartbeats 800000

theorem mordell_weil_rank (G : Type*) [AddCommGroup G] :
    finrank ℚ (ℚ ⊗[ℤ] G) = finrank ℤ G := by
  have h : IsBaseChange ℚ (TensorProduct.mk ℤ ℚ G 1) := TensorProduct.isBaseChange _ _ _
  exact h.finrank_eq

variable {G L E : Type*} [AddCommGroup G] [Module.Finite ℤ G]
  [Field L] [CharZero L] [AddCommGroup E] [Module L E]

theorem mordell_weil_span_bound (log : G →+ E) :
    finrank L (Submodule.span L (Set.range log)) ≤ finrank ℤ G := by
  let T : (L ⊗[ℤ] G) →ₗ[L] E :=
    TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton L (G →ₗ[ℤ] E) log.toIntLinearMap)
  have h : IsBaseChange L (TensorProduct.mk ℤ L G 1) := TensorProduct.isBaseChange _ _ _
  have hs : Submodule.span L (Set.range log) ≤ LinearMap.range T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    refine ⟨(1 : L) ⊗ₜ[ℤ] x,?_⟩
    change (1 : L) • log x = log x
    exact one_smul L _
  exact (Submodule.finrank_mono hs).trans ((LinearMap.finrank_range_le T).trans_eq h.finrank_eq)

theorem mordell_weil_proper {g : ℕ} (log : G →+ (Fin g → L))
    (trans : (Fin g → L) ≃ₗ[L] E) (hr : finrank ℤ G < g) :
    Submodule.span L (Set.range fun x => trans (log x)) ≠ ⊤ := by
  have hb : finrank L (Submodule.span L (Set.range fun x => trans (log x))) ≤ finrank ℤ G :=
    mordell_weil_span_bound (L := L) (trans.toLinearMap.toAddMonoidHom.comp log)
  intro h
  rw [h,finrank_top,← trans.finrank_eq,finrank_pi,Fintype.card_fin] at hb
  exact hr.not_ge hb

theorem mordell_weil_gap_proper {g : ℕ} (log : G →+ (Fin g → L))
    (trans : (Fin g → L) ≃ₗ[L] E) (hr : finrank ℤ G + 2 ≤ g) :
    Submodule.span L (Set.range fun x => trans (log x)) ≠ ⊤ :=
  mordell_weil_proper log trans (by omega)

end Q484.Curve
