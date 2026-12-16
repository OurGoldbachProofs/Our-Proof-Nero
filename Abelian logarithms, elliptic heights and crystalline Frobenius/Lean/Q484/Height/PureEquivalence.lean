import Q484.Height.PureCopies

namespace Q484.Height

variable {I Γ K : Type} [Field K] [Group Γ] [LinearOrder I]

theorem pure_iff (ρ : Γ →* Equiv.Perm (MOneCoords I K)) (g : Γ)
    (e n : K) (u : I → K × K) (c : PairIndex I → K) :
    (∀ y, withPureCopies ρ g y = heisenberg e n u c y) ↔
      (∀ y, ρ g y = mOneAct e n u c y) := by
  let F := splitPureCopies I K
  have hs (y) : heisenberg e n u c y = F.symm (mOneAct e n u c (F y).1, (F y).2) := by
    funext a
    cases a with
    | log i t => fin_cases t <;> rfl
    | scalar => rfl
    | center => rfl
    | fixed => rfl
    | moving => rfl
  constructor
  · intro h y
    have hy := h (F.symm (y, 0))
    rw [hs] at hy
    change F.symm (ρ g (F (F.symm (y, 0))).1, (F (F.symm (y, 0))).2) = _ at hy
    rw [F.apply_symm_apply] at hy
    exact congrArg Prod.fst (F.symm.injective hy)
  · intro h y
    rw [hs]
    change F.symm (ρ g (F y).1, (F y).2) = _
    rw [h]

end Q484.Height
