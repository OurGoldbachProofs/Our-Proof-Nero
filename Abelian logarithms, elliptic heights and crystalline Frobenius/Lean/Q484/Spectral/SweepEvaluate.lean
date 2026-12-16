import Q484.Spectral.SweepInternal
import Q484.Spectral.SweepEliminate
import Q484.Spectral.SweepFrontierStage

namespace Q484.Spectral
noncomputable section

variable {Edge : Type} {n : ℕ}

abbrev nodeDraw (stop : Edge → ℕ) (D : Edge → Type) (i : Fin n) :=
  (∀ e : nodeInputs stop i, Equiv.Perm (D e.val)) ×
    (∀ e : nodeInputs stop i, D e.val → Bool)

def sweepRead (start stop : Edge → ℕ) (D : Edge → Type) (k : ℕ)
    (x : frontierWords start stop D k) (z : internalWords stop D k)
    (e : Edge) (he : start e ≤ k) : D e :=
  if h : stop e ≤ k then z ⟨e,h⟩ else x ⟨e,he,lt_of_not_ge h⟩

variable [Fintype Edge] [DecidableEq Edge] (start stop : Edge → ℕ)
    (h : ∀ e, start e < stop e) (D : Edge → Type) [∀ e, DecidableEq (D e)]

def sweepFactors
    (V : ∀ i : Fin n, Matrix ((e : nodeOutputs start i) → D e.val)
      ((e : nodeInputs stop i) → D e.val) ℂ)
    (k : ℕ) (hk : k ≤ n)
    (w : ∀ i : Fin k, nodeDraw stop D (Fin.castLE hk i))
    (x : frontierWords start stop D k) (y : frontierWords start stop D 0)
    (z : internalWords stop D k) (j : processedVertices k) : ℂ :=
  match j with
  | none =>
    if (fun e : frontier start stop 0 =>
      sweepRead start stop D k x z e.val (le_trans e.property.1 (Nat.zero_le k))) = y
    then 1 else 0
  | some i =>
    let a := fun e : nodeInputs stop (Fin.castLE hk i) =>
      z ⟨e.val, le_trans e.property.le (Nat.succ_le_of_lt i.isLt)⟩
    let b := fun e : nodeOutputs start (Fin.castLE hk i) =>
      sweepRead start stop D k x z e.val (le_trans e.property.le (Nat.succ_le_of_lt i.isLt))
    legSign (w i).2 a * V (Fin.castLE hk i) b (legPerm (w i).1 a)

end
end Q484.Spectral
