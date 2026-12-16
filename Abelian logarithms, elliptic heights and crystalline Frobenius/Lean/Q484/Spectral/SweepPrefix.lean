import Q484.Spectral.SweepInitialFactors
import Q484.Spectral.SweepRecur
import Q484.Spectral.SweepRealizes

namespace Q484.Spectral
noncomputable section
variable {Edge M : Type} [Fintype Edge] [DecidableEq Edge] {n : ℕ}
  (start stop : Edge → ℕ) (h : ∀ e, start e < stop e)
  (D : Edge → Type) [∀ e, Fintype (D e)] [∀ e, DecidableEq (D e)] [∀ e, Nonempty (D e)]
  (V : M → ∀ i : Fin n, Matrix ((e : nodeOutputs start i) → D e.val)
    ((e : nodeInputs stop i) → D e.val) ℂ)

def prefixDraw (stop : Edge → ℕ) (D : Edge → Type) (i : Fin n)
    (w : ∀ j : Fin i.val, nodeDraw stop D (Fin.castLE i.isLt.le j))
    (last : nodeDraw stop D i) :
    ∀ j : Fin (i.val+1), nodeDraw stop D (Fin.castLE i.isLt j) :=
  Fin.lastCases (motive := fun j => nodeDraw stop D (Fin.castLE i.isLt j)) last w

include h in
set_option maxHeartbeats 900000 in
theorem sweepPrefixRealizes (ε : ℝ) (a b : ℕ → M → ℕ)
    (kind : ∀ i : Fin n, ∀ m, a i.val m + b i.val m ≤ 1)
    (bound : ∀ i : Fin n, ∀ m, frobeniusSq (V m i) /
      (Fintype.card ((e : nodeInputs stop i) → D e.val) : ℝ) ≤
        (ε ^ a i.val m * (1 + ε) ^ b i.val m) ^ 2)
    (k : ℕ) (hk : k ≤ n) :
    SweepRealizes ε (fun m => ∑ j ∈ Finset.range k, a j m)
      (fun m => ∑ j ∈ Finset.range k, b j m)
      (fun m => sweepContract (sweepFactors start stop D (V m) k hk)) := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    apply SweepRealizes.start (fun j => Fin.elim0 j) (Equiv.refl _)
    intro m
    exact sweepInitialFactors start stop h D (V m) _
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    let S := sweepFrontierStage start stop h i D (fun m => V m i) (kind i) (bound i)
    simp only [Finset.sum_range_succ]
    refine (ih (Nat.le_of_succ_le hk)).next S _
      (fun w perm signs => prefixDraw stop D i w (perm, signs)) ?_
    intro m w perm signs
    rw [sweep_recur start stop h D (V m) i]
    simp only [prefixDraw, Fin.lastCases_castSucc, Fin.lastCases_last]
    rfl

end
end Q484.Spectral
