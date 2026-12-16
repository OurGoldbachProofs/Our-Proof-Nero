import Mathlib

namespace Q473Plus.Effect

/-- The bound on the scan occurs only in proofs. -/
def scan (test : ℕ → Bool) (h : ∃ n, test n = true)
    (i : ℕ) (hi : i ≤ Nat.find h) : {n // test n = true ∧ n = Nat.find h} :=
  if ht : test i = true then
    ⟨i, ht, le_antisymm hi (Nat.find_min' h ht)⟩
  else
    have hne : i ≠ Nat.find h := by
      intro he
      apply ht
      rw [he]
      exact Nat.find_spec h
    scan test h (i + 1) (by omega)
termination_by Nat.find h - i
decreasing_by omega

/-- Dovetail the data by scanning an enumeration, including malformed codes. -/
def certificate {α : Type*} (decode : ℕ → α) (onto : Function.Surjective decode)
    (check : α → Bool) (witness : ∃ a, check a = true) :
    {a // check a = true} :=
  have hex : ∃ n, check (decode n) = true := by
    obtain ⟨a, ha⟩ := witness
    obtain ⟨n, hn⟩ := onto a
    exact ⟨n, hn.symm ▸ ha⟩
  let hit := scan (fun n => check (decode n)) hex 0 (Nat.zero_le _)
  ⟨decode hit.val, hit.property.1⟩

/-- A call may increase base dimension without restriction when fibre dimension drops. -/
def familyBound {α : Type*} (dim : α → ℕ × ℕ)
    (step : ∀ a, (∀ b, Prod.Lex (· < ·) (· < ·) (dim b) (dim a) → ℕ) → ℕ)
    (a : α) : ℕ :=
  step a (fun b hb => familyBound dim step b)
termination_by dim a
decreasing_by exact hb

theorem familyBound_correct {α : Type*} (dim : α → ℕ × ℕ)
    (step : ∀ a, (∀ b, Prod.Lex (· < ·) (· < ·) (dim b) (dim a) → ℕ) → ℕ)
    (valid : α → ℕ → Prop)
    (sound : ∀ a (recBound : ∀ b, Prod.Lex (· < ·) (· < ·) (dim b) (dim a) → ℕ),
      (∀ b h, valid b (recBound b h)) → valid a (step a recBound))
    (a : α) : valid a (familyBound dim step a) := by
  rw [familyBound]
  apply sound
  intro b hb
  exact familyBound_correct dim step valid sound b
termination_by dim a
decreasing_by exact hb

end Q473Plus.Effect
