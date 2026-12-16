import Q484.Spectral.SweepGridSum

namespace Q484.Spectral
open Real
open scoped Classical
noncomputable section

variable {S X Y : Type} {D : S → Type} (e : (∀ s, D s) ≃ X × Y)

def gridReindex (V : X → Y → ℂ) : (∀ s, D s) → ℂ :=
  fun z => V (e z).1 (e z).2

theorem gridReindex_sum {ι : Type} [Fintype ι] (V : ι → X → Y → ℂ) :
    gridReindex e (∑ p, V p) = ∑ p, gridReindex e (V p) := by
  funext z
  simp only [gridReindex, Finset.sum_apply]

theorem gridReindex_ne_zero (V : X → Y → ℂ) :
    gridReindex e V ≠ 0 ↔ V ≠ 0 := by
  constructor
  · rintro h rfl
    exact h rfl
  · intro h hz
    apply h
    funext x y
    simpa only [gridReindex, Equiv.apply_symm_apply, Pi.zero_apply] using
      congrFun hz (e.symm (x,y))

variable [Fintype S] [∀ s, Fintype (D s)]

def gridMatrixCost (P : OrdinarySystem S) (a : ℝ) (V : X → Y → ℂ) : ℝ :=
  a * (log (P.value D (gridReindex e V)) / log 2)

def gridTensorSumOfMatrix {r R : ℕ} {M A L l u C δ T : ℝ}
    (P : OrdinarySystem S) (a : ℝ) (V : GridProfile r R l u → X → Y → ℂ)
    (scale : a ∈ Set.Icc (0:ℝ) T) (hn : ∑ p, V p ≠ 0)
    (bound : ∀ p, V p ≠ 0 →
      gridMatrixCost e P a (V p) ≤ gridAllowance r R M A L l u C δ p) :
    GridTensorSum r R M A L l u C δ T (gridMatrixCost e P a (∑ p, V p)) where
  S := S
  P := P
  D := D
  V := fun p => gridReindex e (V p)
  a := a
  scale := scale
  nonzero := by
    rw [← gridReindex_sum]
    exact (gridReindex_ne_zero e _).mpr hn
  bound := fun p hp => bound p ((gridReindex_ne_zero e _).mp hp)
  totalCost := by
    unfold gridMatrixCost
    rw [gridReindex_sum]

end
end Q484.Spectral
