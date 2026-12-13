import Mathlib

/-! Finite histories in Q418, §§2–3. The restricted configuration may depend
on the history, so we relate the two states instead of using a projection. -/

namespace E949.Restriction

open Relation

universe u v w
variable {A : Type u} {B : Type v} {C : Type w}

/-- A condition checks the initial state and every finite continuation. -/
def Condition (step : A → A → Prop) (good : A → Prop) (a : A) : Prop :=
  ∀ ⦃a' : A⦄, ReflTransGen step a a' → good a'

variable {step : A → A → Prop} {good : A → Prop} {a a' : A}

theorem Condition.initial (h : Condition step good a) : good a :=
  h ReflTransGen.refl

theorem Condition.after (h : Condition step good a)
    (path : ReflTransGen step a a') : Condition step good a' := by
  intro a'' rest
  exact h (path.trans rest)

theorem Condition.next (h : Condition step good a)
    (move : step a a') : Condition step good a' :=
  h.after (ReflTransGen.refl.tail move)

theorem condition_iff :
    Condition step good a ↔ good a ∧ ∀ a', step a a' → Condition step good a' := by
  constructor
  · intro h
    exact ⟨h.initial, fun _ move => h.next move⟩
  · rintro ⟨start, follow⟩ last path
    have aux : ∀ x, ReflTransGen step a x → x = a ∨ Condition step good x := by
      intro x hx
      induction hx with
      | refl => exact Or.inl rfl
      | tail _ move ih =>
        right
        rcases ih with eq | h
        · subst_vars
          exact follow _ move
        · exact h.next move
    rcases aux last path with eq | h
    · exact eq.symm ▸ start
    · exact h.initial

/-- A move on the expanded spectrum can be simulated by a finite restricted
history, possibly empty if a copy only relabels unused coordinates. The
one-step proof may use the condition on the current restricted spectrum. -/
def Simulates (large : A → A → Prop) (small : B → B → Prop)
    (ok : B → Prop) (tracks : A → B → Prop) : Prop :=
  ∀ ⦃x y x'⦄, tracks x y → Condition small ok y → large x x' →
    ∃ y', ReflTransGen small y y' ∧ tracks x' y'

variable {small : B → B → Prop} {ok : B → Prop} {tracks : A → B → Prop}
    {b : B}

theorem Simulates.history (sim : Simulates step small ok tracks)
    (start : tracks a b) (allowed : Condition small ok b)
    (path : ReflTransGen step a a') :
    ∃ b', ReflTransGen small b b' ∧ tracks a' b' := by
  induction path with
  | refl => exact ⟨b, ReflTransGen.refl, start⟩
  | tail _ move ih =>
    obtain ⟨y, hy, related⟩ := ih
    obtain ⟨z, hz, finalState⟩ := sim related (allowed.after hy) move
    exact ⟨z, hy.trans hz, finalState⟩

theorem Simulates.liftCondition (sim : Simulates step small ok tracks)
    (reflect : ∀ ⦃x y⦄, tracks x y → ok y → good x)
    (start : tracks a b) (allowed : Condition small ok b) :
    Condition step good a := by
  intro last path
  obtain ⟨y, hy, related⟩ := sim.history start allowed path
  exact reflect related (allowed hy)

/-- One relation handles both restrictions. A type I move may disappear
or stay type I. A type II move with a mixed centre may become type I. -/
theorem fromTwoMoves
    {first second : A → A → Prop} {one two : B → B → Prop}
    (onFirst : ∀ ⦃x y x'⦄, tracks x y →
      Condition (fun s t => one s t ∨ two s t) ok y → first x x' →
      tracks x' y ∨ ∃ y', one y y' ∧ tracks x' y')
    (onSecond : ∀ ⦃x y x'⦄, tracks x y →
      Condition (fun s t => one s t ∨ two s t) ok y → second x x' →
      ∃ y', (one y y' ∨ two y y') ∧ tracks x' y') :
    Simulates (fun s t => first s t ∨ second s t)
      (fun s t => one s t ∨ two s t) ok tracks := by
  intro x y x' related allowed move
  rcases move with h | h
  · rcases onFirst related allowed h with same | ⟨z, hz, endState⟩
    · exact ⟨y, ReflTransGen.refl, same⟩
    · exact ⟨z, ReflTransGen.refl.tail (Or.inl hz), endState⟩
  · obtain ⟨z, hz, endState⟩ := onSecond related allowed h
    exact ⟨z, ReflTransGen.refl.tail hz, endState⟩

#print axioms E949.Restriction.Simulates.liftCondition
#print axioms E949.Restriction.fromTwoMoves

end E949.Restriction
