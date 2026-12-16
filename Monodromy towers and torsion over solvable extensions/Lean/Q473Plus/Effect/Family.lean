import Q473Plus.Effect.Search
import Q473Plus.Effect.Fibre

namespace Q473Plus.Effect

/-- A finite expression after decomposition into strata. The projections
    only evaluate the entries indexed by 0 through n-1. -/
inductive Strata (Child : Type*) where
  | finite (degree : ℕ)
  | recurse (child : Child)
  | add (left right : Strata Child)
  | cover (degree : ℕ) (piece : Strata Child)
  | power (n : ℕ) (closedBase : Child) (fibre : ℕ → Child)

variable {Child : Type*}

def Strata.evaluate (bound : Child → ℕ) : Strata Child → ℕ
  | .finite d => d
  | .recurse b => bound b
  | .add p q => p.evaluate bound + q.evaluate bound
  | .cover d p => d * p.evaluate bound
  | .power n b f => projectionBound (bound b) (fun i => bound (f i)) n

/-- The relation records cardinalities of finite samples. In the power
    case the sample is labelled by natural numbers. -/
inductive Represents (occurs : Child → ℕ → Prop) : Strata Child → ℕ → Prop where
  | finite {d k} (h : k ≤ d) : Represents occurs (.finite d) k
  | recurse {b k} (h : occurs b k) : Represents occurs (.recurse b) k
  | add {p q i j k} (left : Represents occurs p i) (right : Represents occurs q j)
      (h : k ≤ i + j) : Represents occurs (.add p q) k
  | cover {d p k} (parts : Fin d → ℕ) (pieces : ∀ i, Represents occurs p (parts i))
      (h : k ≤ ∑ i, parts i) : Represents occurs (.cover d p) k
  | power {n : ℕ} {b : Child} {f : ℕ → Child} (s : Finset ℕ) (op : List ℕ → Prop)
      (base : ¬ op [] → occurs b s.card)
      (fibres : ∀ xs : List ℕ, xs.length < n → op xs →
        ∃ bad : Finset ℕ, occurs (f xs.length) bad.card ∧
          ∀ x ∈ s, ¬ op (x :: xs) → x ∈ bad)
      (top : ∀ xs : List ℕ, xs.length = n → (∀ x ∈ xs, x ∈ s) → ¬ op xs) :
      Represents occurs (.power n b f) s.card

theorem Represents.le_evaluate {occurs : Child → ℕ → Prop}
    {p : Strata Child} {k : ℕ} (h : Represents occurs p k)
    (bound : Child → ℕ) (ih : ∀ b n, occurs b n → n ≤ bound b) :
    k ≤ p.evaluate bound := by
  induction h with
  | finite h => exact h
  | recurse h => exact ih _ _ h
  | add _ _ h hl hr => exact h.trans (Nat.add_le_add hl hr)
  | @cover d p k parts _ h hp =>
    apply h.trans
    calc
      _ ≤ ∑ _i : Fin d, p.evaluate bound := Finset.sum_le_sum (fun i _ => hp i)
      _ = _ := by simp [Strata.evaluate]
  | @power n b f s op base fibres top =>
    apply fibrePower_count s op (bound b) n (fun i => bound (f i))
      (fun h => ih _ _ (base h)) _ top
    intro xs hx ho
    obtain ⟨bad, hb, hs⟩ := fibres xs hx ho
    exact ⟨bad, ih _ _ hb, hs⟩

variable {α : Type*} (dim : α → ℕ × ℕ)

def Smaller (a : α) := {b : α // Prod.Lex (· < ·) (· < ·) (dim b) (dim a)}

def countFamilies (split : ∀ a, Strata (Smaller dim a)) (a : α) : ℕ :=
  familyBound dim (fun x recBound =>
    (split x).evaluate (fun b => recBound b.val b.property)) a

theorem countFamilies_correct (split : ∀ a, Strata (Smaller dim a))
    (occurs : α → ℕ → Prop)
    (decompose : ∀ a k, occurs a k →
      Represents (fun b : Smaller dim a => occurs b.val) (split a) k)
    (a : α) (k : ℕ) (hk : occurs a k) : k ≤ countFamilies dim split a := by
  unfold countFamilies
  refine familyBound_correct dim _ (fun x t => ∀ j, occurs x j → j ≤ t) ?_ a k hk
  intro x recBound ih j hj
  exact (decompose x j hj).le_evaluate (fun b => recBound b.val b.property)
    (fun b => ih b.val b.property)

end Q473Plus.Effect
