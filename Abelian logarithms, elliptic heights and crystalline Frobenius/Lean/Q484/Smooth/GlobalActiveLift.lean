import Q484.Smooth.GlobalActiveOption
import Q484.Smooth.SimplexNodes

namespace Q484.Smooth
open Matrix
noncomputable section

variable {β G : Type} {d k k₃ N J : ℕ} [NeZero N]
    (q : Fin k × β → G → Fin d → ZMod N)
    (f : Fin k × β → JetIndex d J × G)

def globalActiveX (r : Fin k × β) (j : Fin d) : ℕ :=
  (q r (f r).2 j).val + N * (f r).1.val j

theorem globalActiveX_mod (r : Fin k × β) (j : Fin d) :
    q r (f r).2 j = (globalActiveX q f r j : ZMod N) := by
  simp [globalActiveX, ZMod.natCast_zmod_val]

theorem globalActiveX_node (M : Fin k × β → Matrix (Fin d) (Fin d) ℂ) (r : Fin k × β) :
    simplexNode (M r) (q r (f r).2) (f r).1 =
      M r *ᵥ (fun j => (globalActiveX q f r j : ℂ)) := by
  unfold simplexNode
  apply congrArg (M r).mulVec
  funext j
  simp [globalActiveX]

variable (hq : ∀ r, Function.Bijective (q r)) (e : Fin k₃ ≃ Fin k × β × Fin d)
    (p : Fin k → β × Fin d) (z : Fin k × β → JetIndex d J)
    (w : activeRest (activeEmbedding e p) → Fin N) (i : Fin k → Fin N)

def activeJetDigits (j : Fin k₃) : ℕ :=
  (z ((e j).1,(e j).2.1)).val (e j).2.2

theorem globalActiveX_option [DecidableEq β] (t : Fin k) (a : Option (β × Fin d)) :
    (if a = some (p t) then ((i t).val : ℂ) else 0) +
      activeOptionOffset e p w (activeJetDigits e z) t a =
    a.elim 1 (fun b => (globalActiveX q
      (globalRegister q hq e (activePick (activeEmbedding e p)) J ((z,w),i))
      (t,b.1) b.2 : ℂ)) := by
  rw [activeOptionOffset_eq]
  cases a with
  | none => rfl
  | some b =>
    let r := (t,b.1)
    let v := fun j : Fin d =>
      ((activeGrid (activeEmbedding e p) N (w,i) (e.symm (t,b.1,j))).val : ZMod N)
    have h : q r (globalRegister q hq e (activePick (activeEmbedding e p)) J
        ((z,w),i) r).2 = v :=
      (Equiv.ofBijective (q r) (hq r)).apply_symm_apply v
    change _ = (((q r (globalRegister q hq e (activePick (activeEmbedding e p)) J
      ((z,w),i) r).2 b.2).val + N * (z r).val b.2 : ℕ) : ℂ)
    rw [h]
    simp [Option.elim, activeJetDigits, v, r, ZMod.val_natCast, Nat.mod_eq_of_lt (Fin.isLt _)]

end
end Q484.Smooth
