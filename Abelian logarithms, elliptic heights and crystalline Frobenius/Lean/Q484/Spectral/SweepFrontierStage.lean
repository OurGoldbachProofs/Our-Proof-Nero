import Q484.Spectral.SweepFrontier
import Q484.Spectral.SweepExecution

namespace Q484.Spectral
noncomputable section

variable {Edge M : Type} [Fintype Edge] [DecidableEq Edge] {n : ℕ}

abbrev frontierWords (start stop : Edge → ℕ) (D : Edge → Type) (k : ℕ) :=
  (e : frontier start stop k) → D e.val

def sweepFrontierStage (start stop : Edge → ℕ) (h : ∀ e, start e < stop e)
    (i : Fin n) (D : Edge → Type) [∀ e, Fintype (D e)] [∀ e, DecidableEq (D e)]
    [Nonempty ((e : nodeInputs stop i) → D e.val)]
    {ε : ℝ} {a b : M → ℕ}
    (V : M → Matrix ((e : nodeOutputs start i) → D e.val)
      ((e : nodeInputs stop i) → D e.val) ℂ)
    (kind : ∀ m, a m + b m ≤ 1)
    (bound : ∀ m, frobeniusSq (V m) /
      (Fintype.card ((e : nodeInputs stop i) → D e.val) : ℝ) ≤
        (ε ^ a m * (1 + ε) ^ b m) ^ 2) :
    SweepStage M (frontierWords start stop D i.val)
      (frontierWords start stop D (i.val+1)) ε a b where
  α := nodeInputs stop i
  d := fun e => D e.val
  ι := (e : nodeOutputs start i) → D e.val
  τ := (e : nodeCarry start stop i) → D e.val
  pre := (frontierWordsBefore start stop h i D).symm
  post := frontierWordsAfter start stop h i D
  V := V
  kind := kind
  bound := bound

end
end Q484.Spectral
