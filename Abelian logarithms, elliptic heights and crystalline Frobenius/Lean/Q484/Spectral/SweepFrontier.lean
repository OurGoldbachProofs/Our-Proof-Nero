import Mathlib

namespace Q484.Spectral

variable {Edge : Type*} {n : ℕ}

abbrev frontier (start stop : Edge → ℕ) (k : ℕ) :=
  {e // start e ≤ k ∧ k < stop e}

abbrev nodeInputs (stop : Edge → ℕ) (i : Fin n) :=
  {e // stop e = i.val + 1}

abbrev nodeOutputs (start : Edge → ℕ) (i : Fin n) :=
  {e // start e = i.val + 1}

abbrev nodeCarry (start stop : Edge → ℕ) (i : Fin n) :=
  {e // start e ≤ i.val ∧ i.val + 1 < stop e}

abbrev portWords (D : Edge → Type*) (P : Edge → Prop) :=
  (e : Subtype P) → D e.val

private def splitPorts (P Q R : Edge → Prop) [DecidablePred Q]
    (h : ∀ e, P e ↔ Q e ∨ R e) (dis : ∀ e, Q e → ¬ R e) :
    Subtype P ≃ Subtype Q ⊕ Subtype R where
  toFun e := if hq : Q e.val then .inl ⟨e.val,hq⟩ else
    .inr ⟨e.val, ((h _).mp e.property).resolve_left hq⟩
  invFun
    | .inl e => ⟨e.val, (h _).mpr (.inl e.property)⟩
    | .inr e => ⟨e.val, (h _).mpr (.inr e.property)⟩
  left_inv e := by by_cases hq : Q e.val <;> simp [hq]
  right_inv z := by
    rcases z with (e | e)
    · simp [e.property]
    · have hn : ¬ Q e.val := fun hq => dis _ hq e.property
      simp [hn]

private def splitWords (P Q R : Edge → Prop) [DecidablePred Q]
    (h : ∀ e, P e ↔ Q e ∨ R e) (dis : ∀ e, Q e → ¬ R e) (D : Edge → Type*) :
    portWords D P ≃ portWords D Q × portWords D R where
  toFun x := (fun e => x ⟨e.val, (h _).mpr (.inl e.property)⟩,
    fun e => x ⟨e.val, (h _).mpr (.inr e.property)⟩)
  invFun y e := if hq : Q e.val then y.1 ⟨e.val,hq⟩ else
    y.2 ⟨e.val, ((h _).mp e.property).resolve_left hq⟩
  left_inv x := by
    funext e
    by_cases hq : Q e.val <;> simp [hq]
  right_inv y := by
    apply Prod.ext
    · funext e
      simp [e.property]
    · funext e
      have hn : ¬ Q e.val := fun hq => dis _ hq e.property
      simp [hn]

variable (start stop : Edge → ℕ) (h : ∀ e, start e < stop e) (i : Fin n)

def frontierBefore : frontier start stop i.val ≃ nodeInputs stop i ⊕ nodeCarry start stop i :=
  splitPorts (fun e => start e ≤ i.val ∧ i.val < stop e)
    (fun e => stop e = i.val+1) (fun e => start e ≤ i.val ∧ i.val+1 < stop e)
    (fun e => by have := h e; omega) (fun e => by omega)

def frontierAfter : frontier start stop (i.val+1) ≃ nodeOutputs start i ⊕ nodeCarry start stop i :=
  splitPorts (fun e => start e ≤ i.val+1 ∧ i.val+1 < stop e)
    (fun e => start e = i.val+1) (fun e => start e ≤ i.val ∧ i.val+1 < stop e)
    (fun e => by have := h e; omega) (fun e => by omega)

def frontierWordsBefore (D : Edge → Type*) :
    ((e : frontier start stop i.val) → D e.val) ≃
      ((e : nodeInputs stop i) → D e.val) × ((e : nodeCarry start stop i) → D e.val) :=
  splitWords (fun e => start e ≤ i.val ∧ i.val < stop e)
    (fun e => stop e = i.val+1) (fun e => start e ≤ i.val ∧ i.val+1 < stop e)
    (fun e => by have := h e; omega) (fun e => by omega) D

def frontierWordsAfter (D : Edge → Type*) :
    ((e : frontier start stop (i.val+1)) → D e.val) ≃
      ((e : nodeOutputs start i) → D e.val) × ((e : nodeCarry start stop i) → D e.val) :=
  splitWords (fun e => start e ≤ i.val+1 ∧ i.val+1 < stop e)
    (fun e => start e = i.val+1) (fun e => start e ≤ i.val ∧ i.val+1 < stop e)
    (fun e => by have := h e; omega) (fun e => by omega) D

include h in
theorem frontier_zero : frontier start stop 0 = {e // start e = 0} := by
  have hp : (fun e => start e ≤ 0 ∧ 0 < stop e) = (fun e => start e = 0) := by
    funext e
    have := h e
    exact propext (by omega)
  exact congrArg Subtype hp

include h in
theorem frontier_end (bound : ∀ e, stop e ≤ n+1) :
    frontier start stop n = {e // stop e = n+1} := by
  have hp : (fun e => start e ≤ n ∧ n < stop e) = (fun e => stop e = n+1) := by
    funext e
    have he := h e
    have hb := bound e
    exact propext (by omega)
  exact congrArg Subtype hp

end Q484.Spectral
