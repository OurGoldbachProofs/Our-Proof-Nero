import Q484.Spectral.ChainNetwork
import Q484.Spectral.ActualStep

namespace Q484.Spectral
open scoped Classical

variable {s d : ℕ} {C H : Type}

theorem pathRead (u : ∀ i, pathState s C H i) (j : Fin s) :
    (pathSplit s C H).symm u j.castSucc = (u (.inr j.rev), u (.inl (.inr j.rev))) := by
  have h := (pathSplit s C H).apply_symm_apply u
  have h₁ := congrFun h (.inr j.rev)
  have h₂ := congrFun h (.inl (.inr j.rev))
  change ((pathSplit s C H).symm u j.rev.rev.castSucc).1 = _ at h₁
  change ((pathSplit s C H).symm u j.rev.rev.castSucc).2 = _ at h₂
  rw [Fin.rev_rev] at h₁ h₂
  exact Prod.ext h₁ h₂

theorem pathInitial (u : ∀ i, pathState s C H i) :
    (pathSplit s C H).symm u (Fin.last s) = u (.inl (.inl 0)) :=
  congrFun ((pathSplit s C H).apply_symm_apply u) (.inl (.inl 0))

def stepInputs (j : Fin s) (z : ∀ i, transferInput s d C H i) :
    ∀ i, correctionTarget C H i
  | (false,false) => ((pathSplit s C H).symm (fun i => (z i).2.2) j.succ).1
  | (false,true) => ((pathSplit s C H).symm (fun i => (z i).2.2) j.succ).2
  | (true,false) => (decide (wordAt (fun i => (z i).2.1) j.rev = (1 : Fin 2)),
      (z (.inl (.inr j.rev))).1)
  | (true,true) => (z (.inr j.rev)).1

theorem middleFactor (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (j : Fin s) (U : Bool → Matrix H H ℂ) (A B : Matrix (C × H) (C × H) ℂ)
    (h : ∀ w (u v : C × H), M w j.rev.val u v =
      wireEnd u.1 v.1 * U (decide (w j.rev = 1)) u.2 v.2 +
      (if decide (w j.rev = 1) then A else B) u v) :
    chainFactor M R L (.inl j) = fun z => actualStep U A B (stepInputs j z) := by
  funext z
  change M (wordAt (fun i => (z i).2.1)) j.rev.val
    ((pathSplit s C H).symm (fun i => (z i).1) j.castSucc)
    ((pathSplit s C H).symm (fun i => (z i).2.2) j.succ) = _
  rw [h, pathRead]
  rfl

end Q484.Spectral
