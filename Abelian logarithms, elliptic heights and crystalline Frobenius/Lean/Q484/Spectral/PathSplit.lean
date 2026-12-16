import Q484.Spectral.ExtendedNetwork
import Q484.Spectral.TransferPath

namespace Q484.Spectral

/- The left endpoint contains the initial state. The right endpoint
   has no internal index. Station j carries the output of step j,
   with its first component at the horizontal projection. -/
abbrev pathState (s : ℕ) (C H : Type) : ExtendedSites s → Type
  | .inl (.inl i) => Fin.cases (C × H) (fun _ => Unit) i
  | .inl (.inr _) => H
  | .inr _ => C

instance pathStateFinite (s : ℕ) (C H : Type) [Fintype C] [Fintype H]
    (i : ExtendedSites s) : Fintype (pathState s C H i) := by
  rcases i with ((i | i) | i)
  · cases i using Fin.cases
    · exact inferInstanceAs (Fintype (C × H))
    · exact inferInstanceAs (Fintype Unit)
  · exact inferInstanceAs (Fintype H)
  · exact inferInstanceAs (Fintype C)

def pathJoin {s : ℕ} {C H : Type} (y : ∀ i, pathState s C H i) (j : Fin (s+1)) : C × H :=
  if h : j.val < s then
    (y (.inr (⟨j.val,h⟩ : Fin s).rev), y (.inl (.inr (⟨j.val,h⟩ : Fin s).rev)))
  else y (.inl (.inl 0))

theorem pathJoin_rev {s : ℕ} {C H : Type} (y : ∀ i, pathState s C H i) (i : Fin s) :
    pathJoin y i.rev.castSucc = ((y (.inr i) : C), (y (.inl (.inr i)) : H)) := by
  unfold pathJoin
  refine Eq.trans (b := ((y (.inr i.rev.rev) : C), (y (.inl (.inr i.rev.rev)) : H))) ?_
    (congrArg (fun j : Fin s => ((y (.inr j) : C), (y (.inl (.inr j)) : H))) (by simp : i.rev.rev = i))
  exact dite_eq_left (show i.rev.castSucc.val < s from i.rev.isLt)

def pathSplit (s : ℕ) (C H : Type) :
    (Fin (s+1) → C × H) ≃ (∀ i, pathState s C H i) where
  toFun v
    | .inl (.inl i) => Fin.cases (motive := fun j => pathState s C H (.inl (.inl j)))
        (v (Fin.last s)) (fun _ => ()) i
    | .inl (.inr j) => (v j.rev.castSucc).2
    | .inr j => (v j.rev.castSucc).1
  invFun y := pathJoin y
  left_inv v := by
    funext j
    cases j using Fin.lastCases
    · simp [pathJoin]
      rfl
    · rename_i i
      simp [pathJoin, i.isLt]
  right_inv y := by
    funext i
    rcases i with ((i | i) | i)
    · fin_cases i
      · simp [pathJoin]
        rfl
      · change () = (y (.inl (.inl 1)) : Unit)
        exact Subsingleton.elim _ _
    · exact congrArg Prod.snd (pathJoin_rev y i)
    · exact congrArg Prod.fst (pathJoin_rev y i)

open scoped Classical

theorem pathSplit_sum (s : ℕ) (C H : Type) [Fintype C] [Fintype H]
    (f : (∀ i, pathState s C H i) → ℂ) :
    ∑ v, f (pathSplit s C H v) = ∑ y, f y :=
  (pathSplit s C H).sum_comp f

end Q484.Spectral
