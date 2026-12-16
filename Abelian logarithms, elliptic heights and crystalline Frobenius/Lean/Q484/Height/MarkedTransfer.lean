import Q484.Height.MarkedSplitting
import Q484.Height.MarkedBasis

namespace Q484.Height
variable {E A Γ Δ X : Type} [AddCommGroup E] [AddCommGroup A]
  [Group Γ] [Group Δ] [DistribMulAction Γ E] [DistribMulAction Δ A]
  (N : ℕ) (j : E →+ A) (P : E)

/-- In a common geometric basis the finite and absolute actions agree
pointwise. One division point and the killed subgroup suffice for descent. -/
theorem markedInBasis_restrict (hj : Function.Injective j)
    (Q : E) (hQ : N • Q = P)
    (torsion : ∀ y : A, N • y = 0 → ∃ z, j z = y)
    (fixed : ∀ a : Γ, a • P = P) (fixed' : ∀ a : Δ, a • j P = j P)
    (g : Γ) (d : Δ) (comm : ∀ y, j (g • y) = d • j y)
    (b : MarkedDivision N (j P) ≃ X) :
    markedInBasis N P fixed ((markedSplittingEquiv N j P hj Q hQ torsion).trans b) g =
      markedInBasis N (j P) fixed' b d := by
  apply Equiv.ext
  intro x
  let f := markedSplittingEquiv N j P hj Q hQ torsion
  change b (f (markedTranslate N P fixed g (f.symm (b.symm x)))) =
    b (markedTranslate N (j P) fixed' d (b.symm x))
  have h : ∀ z, f (markedTranslate N P fixed g z) =
      markedTranslate N (j P) fixed' d (f z) :=
    markedBaseChange_action N j P g d fixed fixed' comm
  rw [h,f.apply_symm_apply]

end Q484.Height
