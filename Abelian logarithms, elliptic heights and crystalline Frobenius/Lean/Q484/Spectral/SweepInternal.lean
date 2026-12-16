import Q484.Spectral.SweepFrontier

namespace Q484.Spectral

variable {Edge : Type*} {n : ℕ} (stop : Edge → ℕ) (i : Fin n) (D : Edge → Type*)

abbrev internalWords (stop : Edge → ℕ) (D : Edge → Type*) (k : ℕ) :=
  (e : {e // stop e ≤ k}) → D e.val

def internalWordsStep :
    ((e : nodeInputs stop i) → D e.val) × internalWords stop D i.val ≃
      internalWords stop D (i.val + 1) where
  toFun z e := if h : stop e.val = i.val + 1 then z.1 ⟨e.val, h⟩ else
    z.2 ⟨e.val, Nat.le_of_lt_succ (lt_of_le_of_ne e.property h)⟩
  invFun x := (fun e => x ⟨e.val, e.property.le⟩,
    fun e => x ⟨e.val, Nat.le_succ_of_le e.property⟩)
  left_inv z := by
    apply Prod.ext
    · funext e
      simp [e.property]
    · funext e
      have hn : stop e.val ≠ i.val + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le e.property)
      simp [hn]
  right_inv x := by
    funext e
    by_cases h : stop e.val = i.val + 1 <;> simp [h]

@[simp] theorem internalWordsStep_input
    (z : ((e : nodeInputs stop i) → D e.val) × internalWords stop D i.val)
    (e : nodeInputs stop i) :
    internalWordsStep stop i D z ⟨e.val, e.property.le⟩ = z.1 e := by
  simp [internalWordsStep, e.property]

@[simp] theorem internalWordsStep_old
    (z : ((e : nodeInputs stop i) → D e.val) × internalWords stop D i.val)
    (e : {e // stop e ≤ i.val}) :
    internalWordsStep stop i D z ⟨e.val, Nat.le_succ_of_le e.property⟩ = z.2 e := by
  have hn : stop e.val ≠ i.val + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le e.property)
  simp [internalWordsStep, hn]

def internalWordsZero (start : Edge → ℕ) (h : ∀ e, start e < stop e) :
    Unit ≃ internalWords stop D 0 where
  toFun _ e := False.elim (not_lt_of_ge (Nat.le_trans e.property (Nat.zero_le _)) (h e.val))
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := by
    funext e
    exact False.elim (not_lt_of_ge (Nat.le_trans e.property (Nat.zero_le _)) (h e.val))

/-- The extra vertex is the boundary identity. -/
abbrev processedVertices (k : ℕ) := Option (Fin k)

def processedStep (k : ℕ) : Option (processedVertices k) ≃ processedVertices (k+1) where
  toFun
    | none => some (Fin.last k)
    | some none => none
    | some (some j) => some j.castSucc
  invFun
    | none => some none
    | some j => Fin.lastCases (motive := fun _ => Option (processedVertices k))
        none (fun a => some (some a)) j
  left_inv z := by
    rcases z with _ | (_ | j) <;> simp
  right_inv z := by
    cases z with
    | none => rfl
    | some j => cases j using Fin.lastCases <;> simp

@[simp] theorem processedStep_new (k : ℕ) :
    processedStep k none = some (Fin.last k) := rfl

@[simp] theorem processedStep_initial (k : ℕ) :
    processedStep k (some none) = none := rfl

@[simp] theorem processedStep_old (k : ℕ) (j : Fin k) :
    processedStep k (some (some j)) = some j.castSucc := rfl

end Q484.Spectral
