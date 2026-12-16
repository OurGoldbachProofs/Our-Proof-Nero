import Mathlib

namespace Q484.TraceFull

variable {K : Type} {σ : K → Type}

/-- Disjoint free letters, with a single shared pair of constants. For a
fixed local alphabet S use σ := fun _ : K => S. -/
def unionLabel (mask : ∀ k, σ k → Option Bool) (k : K) (i : σ k) :
    Bool ⊕ Sigma σ :=
  match mask k i with
  | some b => .inl b
  | none => .inr ⟨k, i⟩

def unionMask (mask : ∀ k, σ k → Option Bool) : Bool ⊕ Sigma σ → Option Bool
  | .inl b => some b
  | .inr a => mask a.1 a.2

noncomputable def unionAssign (z : ∀ k, σ k → ℂ) : Bool ⊕ Sigma σ → ℂ
  | .inl b => if b then 1 else 0
  | .inr a => z a.1 a.2

theorem unionMask_pull (mask : ∀ k, σ k → Option Bool)
    (w : Bool ⊕ Sigma σ → ℂ)
    (hw : ∀ i b, unionMask mask i = some b → w i = if b then 1 else 0)
    (k : K) : ∀ i b, mask k i = some b →
      w (unionLabel mask k i) = if b then 1 else 0 := by
  intro i b h
  apply hw
  simp [unionLabel, h, unionMask]

theorem unionAssign_mask (mask : ∀ k, σ k → Option Bool) (z : ∀ k, σ k → ℂ)
    (hz : ∀ k i b, mask k i = some b → z k i = if b then 1 else 0) :
    ∀ i b, unionMask mask i = some b → unionAssign z i = if b then 1 else 0 := by
  rintro (a | ⟨k,i⟩) b h
  · have : a = b := Option.some.inj h
    subst b
    rfl
  · exact hz k i b h

theorem unionAssign_label (mask : ∀ k, σ k → Option Bool) (z : ∀ k, σ k → ℂ)
    (hz : ∀ k i b, mask k i = some b → z k i = if b then 1 else 0)
    (k : K) (i : σ k) : unionAssign z (unionLabel mask k i) = z k i := by
  cases h : mask k i with
  | none => simp [unionLabel, h, unionAssign]
  | some b => simp [unionLabel, h, unionAssign, hz k i b h]

theorem unionAssign_bound (z : ∀ k, σ k → ℂ) (r : ℕ) (B : ℝ)
    (hB : 1 + 2 / (2 : ℝ)^r ≤ B)
    (h : ∀ k i, ‖z k i‖ + 2 / (2 : ℝ)^r ≤ B) :
    ∀ i, ‖unionAssign z i‖ + 2 / (2 : ℝ)^r ≤ B := by
  rintro (b | ⟨k,i⟩)
  · have hb : ‖unionAssign z (.inl b)‖ ≤ 1 := by cases b <;> simp [unionAssign]
    exact (add_le_add hb le_rfl).trans hB
  · exact h k i

theorem unionAssign_range (z : ∀ k, σ k → ℂ) (r : ℕ)
    (h : ∀ k i, ‖z k i‖ ≤ (2 : ℝ)^r) :
    ∀ i, ‖unionAssign z i‖ ≤ (2 : ℝ)^r := by
  rintro (b | ⟨k,i⟩)
  · have hb : ‖unionAssign z (.inl b)‖ ≤ 1 := by cases b <;> simp [unionAssign]
    exact hb.trans (one_le_pow₀ (by norm_num))
  · exact h k i

theorem unionAssign_matrix {I J : Type} (mask : ∀ k, σ k → Option Bool)
    (z : ∀ k, σ k → ℂ)
    (hz : ∀ k i b, mask k i = some b → z k i = if b then 1 else 0)
    (k : K) (A : Matrix I J (σ k)) :
    (A.map (unionLabel mask k)).map (unionAssign z) = A.map (z k) := by
  ext i j
  exact unionAssign_label mask z hz k (A i j)

end Q484.TraceFull
