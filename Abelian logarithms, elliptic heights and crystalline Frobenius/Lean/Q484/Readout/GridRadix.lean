import Q484.Criterion.JetCoefficients
import Q484.Readout.RadixNetwork

/-! The shift grid in line 1023 includes zero. The separate Laurent variable
in lines 4802–4804 runs over the nonzero tail of a grid with one extra point. -/
namespace Q484.Readout
open Q484.Criterion

theorem gridNode_zero (F : Type) [Field F] (D : ℕ) :
    gridNode F (0 : Fin (D+1)) = 0 := by simp [gridNode]

theorem gridNode_tail (D : ℕ) (j : Fin D) :
    gridNode ℂ j.succ = radixNode j := rfl

theorem gridNode_tail_ne (D : ℕ) (j : Fin D) :
    gridNode ℂ j.succ ≠ 0 := radixNode_ne j

theorem gridNode_tail_injective (D : ℕ) :
    Function.Injective (fun j : Fin D => gridNode ℂ j.succ) :=
  radixNode_injective D

theorem gridNode_not_all_nonzero (D : ℕ) :
    ¬ ∀ j : Fin (D+1), gridNode ℂ j ≠ 0 :=
  fun h => h 0 (gridNode_zero ℂ D)

theorem radixNode_range (D : ℕ) :
    Set.range (@radixNode D) = Set.range (@gridNode ℂ _ (D+1)) \ {0} := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨⟨j.succ, gridNode_tail D j⟩, radixNode_ne j⟩
  · rintro ⟨⟨j, rfl⟩, hj⟩
    cases j using Fin.cases with
    | zero => exact False.elim (hj (gridNode_zero ℂ D))
    | succ i => exact ⟨i, (gridNode_tail D i).symm⟩

/-- For a genuine negative power the cancellation required in the
shifted representation fails at the initial node. -/
theorem gridNode_zero_no_inverse (D r : ℕ) (hr : 0 < r) :
    ¬ ∃ y : ℂ, gridNode ℂ (0 : Fin (D+1)) ^ r * y = 1 := by
  simp [gridNode_zero, zero_pow hr.ne']

end Q484.Readout

