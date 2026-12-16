import Q473Plus.Lie.TermClauses

namespace Q473Plus.Cad.Skolem
open Q473Plus.Lie.Greenberg

abbrev Input (σ : Type) := Term × Term × Term × Term × List Term × (σ → Term)

variable {σ : Type} [Fintype σ] [Encodable σ]

def enumerate (c : ℕ → Input σ → Clause) (i : ℕ) : Clause :=
  match (Encodable.decode (Nat.unpair i).2 : Option (Input σ)) with
  | some u => c (Nat.unpair i).1 u
  | none => .top

theorem recover (c : ℕ → Input σ → Clause) (k : ℕ) (u : Input σ) :
    enumerate c (Nat.pair k (Encodable.encode u)) = c k u := by
  simp [enumerate, Nat.unpair_pair, Encodable.encodek]

theorem «prefix» (c : ℕ → Input σ → Clause) (v : Term × Term → Bool) (N : ℕ)
    (h : ∀ k < N, ∀ u, Formula.eval v (c k u) = true) :
    ∀ i < N, Formula.eval v (enumerate c i) = true := by
  intro i hi
  unfold enumerate
  split
  · exact h _ (lt_of_le_of_lt (Nat.unpair_left_le i) hi) _
  · exact Formula.eval_top _

theorem all_iff (c : ℕ → Input σ → Clause) (v : Term × Term → Bool) :
    (∀ i, Formula.eval v (enumerate c i) = true) ↔
      ∀ k u, Formula.eval v (c k u) = true := by
  constructor
  · intro h k u
    rw [← recover c k u]
    exact h _
  · intro h i
    exact «prefix» c v (i+1) (fun k _ => h k) i (Nat.lt_succ_self i)

end Q473Plus.Cad.Skolem

