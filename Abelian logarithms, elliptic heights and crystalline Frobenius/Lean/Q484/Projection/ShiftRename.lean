import Mathlib

open MvPolynomial
namespace Q484.Projection

variable {T I K F : Type*}

def shiftJoin : ((T × I) ⊕ (T × I)) → (T ⊕ T) × I
  | .inl a => (.inl a.1, a.2)
  | .inr a => (.inr a.1, a.2)

def shiftSplit (a : (T ⊕ T) × I) : ((T × I) ⊕ (T × I)) :=
  Sum.elim (fun t => Sum.inl (t, a.2)) (fun t => Sum.inr (t, a.2)) a.1

@[simp] theorem shiftSplit_join (a : ((T × I) ⊕ (T × I))) :
    shiftSplit (shiftJoin a) = a := by
  cases a <;> rfl

@[simp] theorem shiftJoin_split (a : (T ⊕ T) × I) :
    shiftJoin (shiftSplit a) = a := by
  rcases a with ⟨_ | _, _⟩ <;> rfl

variable [Field K] [Field F] [Algebra K F]

theorem shift_rename (p : MvPolynomial ((T ⊕ T) × I) K) (y z : T × I → F) :
    aeval (Sum.elim y z) (rename shiftSplit p) = aeval ((Sum.elim y z) ∘ shiftSplit) p := by
  rw [aeval_rename]

theorem shift_param (p : MvPolynomial (T × I) K) (y z : T × I → F) :
    aeval ((Sum.elim y z) ∘ shiftSplit) (rename (fun a => (Sum.inr a.1, a.2)) p) =
      aeval z p := by
  rw [aeval_rename] <;> rfl

end Q484.Projection
