import Mathlib

namespace Q473Plus.Cad.Skolem

inductive Formula (α : Type) where
  | atom (a : α)
  | top
  | neg (p : Formula α)
  | «conj» (p q : Formula α)
  | «disj» (p q : Formula α)
  | «imp» (p q : Formula α)
  | «iff» (p q : Formula α)

namespace Formula
variable {α : Type}

def eval (v : α → Bool) : Formula α → Bool
  | .atom a => v a
  | .top => true
  | .neg p => !(eval v p)
  | .«conj» p q => (eval v p) && (eval v q)
  | .«disj» p q => (eval v p) || (eval v q)
  | .«imp» p q => (!(eval v p)) || (eval v q)
  | .«iff» p q => (eval v p) == (eval v q)

@[simp] theorem eval_atom (v : α → Bool) (a : α) :
    eval v (.atom a) = true ↔ v a = true := Iff.rfl

@[simp] theorem eval_top (v : α → Bool) : eval v .top = true := rfl

@[simp] theorem eval_neg (v : α → Bool) (p : Formula α) :
    eval v (.neg p) = true ↔ ¬ eval v p = true := by
  rw [eval]
  cases eval v p <;> decide

@[simp] theorem eval_conj (v : α → Bool) (p q : Formula α) :
    eval v (.«conj» p q) = true ↔ (eval v p = true ∧ eval v q = true) := by
  rw [eval]
  cases eval v p <;> cases eval v q <;> decide

@[simp] theorem eval_disj (v : α → Bool) (p q : Formula α) :
    eval v (.«disj» p q) = true ↔ (eval v p = true ∨ eval v q = true) := by
  rw [eval]
  cases eval v p <;> cases eval v q <;> decide

@[simp] theorem eval_imp (v : α → Bool) (p q : Formula α) :
    eval v (.«imp» p q) = true ↔ (eval v p = true → eval v q = true) := by
  rw [eval]
  cases eval v p <;> cases eval v q <;> decide

@[simp] theorem eval_iff (v : α → Bool) (p q : Formula α) :
    eval v (.«iff» p q) = true ↔ (eval v p = true ↔ eval v q = true) := by
  rw [eval]
  cases eval v p <;> cases eval v q <;> decide

end Formula
end Q473Plus.Cad.Skolem

