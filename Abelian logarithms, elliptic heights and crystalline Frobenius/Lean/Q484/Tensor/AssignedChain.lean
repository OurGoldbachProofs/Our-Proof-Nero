import Q484.Spectral.AssignedPolynomial
import Q484.Spectral.WeightedChain

namespace Q484.Tensor
open Q484.Spectral Polynomial

variable {s d t A ρ : ℕ} {I H : Type} [DecidableEq I]

def stationAtBit {X : Type} [Zero X] (c : Fin s → Fin 2 → X)
    (w : Fin s → Fin 2) (n : ℕ) : X :=
  if hn : n < s then c ⟨n,hn⟩ (w ⟨n,hn⟩) else 0

@[simp] theorem stationAtBit_val {X : Type} [Zero X] (c : Fin s → Fin 2 → X)
    (w : Fin s → Fin 2) (i : Fin s) : stationAtBit c w i.val = c i (w i) := by
  simp [stationAtBit, i.isLt]

variable (c : Fin s → Fin 2 → Fin A → Matrix H H GaussianInt[X])
  (P : Fin s → Fin 2 → Matrix (Fin A × (I × H)) (Fin ρ) GaussianInt[X])
  (Q : Fin s → Fin 2 → Matrix (Fin ρ) (Fin A × (I × H)) GaussianInt[X])

noncomputable def assignedStation (w : Fin s → Fin 2) (n : ℕ) :=
  assignedPolynomial (stationAtBit c w n) (stationAtBit P w n) (stationAtBit Q w n)

theorem assignedStation_bit (i : Fin s) (w w' : Fin s → Fin 2) (h : w i = w' i) :
    stationAtBit c w i.val = stationAtBit c w' i.val ∧
    stationAtBit P w i.val = stationAtBit P w' i.val ∧
    stationAtBit Q w i.val = stationAtBit Q w' i.val := by
  simp [h]

variable [Fintype I] [Fintype H] [DecidableEq H]

theorem assignedStation_eval (i : Fin s) (w : Fin s → Fin 2)
    (f : GaussianInt →+* ℂ) (l m : ℕ) (z : ℂ) (hz : z ≠ 0) :
    (assignedStation c P Q w i.val).map (gaussianEval f (l+m) z) =
      assignedBlocks (repeatedInput I (fun j => (c i (w i) j).map (gaussianEval f (l+m) z))) +
        (P i (w i) * Q i (w i)).map (gaussianEval f (l+m) z) ∧
    ((P i (w i) * Q i (w i)).map (gaussianEval f (l+m) z)).rank ≤ ρ := by
  simp only [assignedStation, stationAtBit_val]
  exact assignedPolynomial_eval _ _ _ f l m z hz

variable (q : GaussianInt[X])
    (L : Matrix (EndIndex s d) (Fin A × (I × H)) GaussianInt[X])
    (R : Matrix (Fin A × (I × H)) (EndIndex s d) GaussianInt[X])

noncomputable def assignedChain : ChainEntries s d t → GaussianInt[X] :=
  weightedChain q (assignedStation c P Q) L R

theorem assignedChain_eq : assignedChain (t := t) c P Q q L R =
    weightedChain q (fun w j => assignedPolynomial (stationAtBit c w j)
      (stationAtBit P w j) (stationAtBit Q w j)) L R := rfl

/-- The letter at zero acts first on a column. The leftmost factor
has index s-1. This also covers the empty product. -/
theorem assignedChain_eval (N l m r : ℕ) (z : ℂ) (hz : z ≠ 0) (b : Bool) :
    let f := if b then gaussianPlus else gaussianMinus
    signedEvaluation (t := t) (assignedChain c P Q q L R) N z b =
      (gaussianEval f N z q * z ^ (t*(l+s*m+r))) •
        (fun y => ∏ k : Fin t,
          (L.map (gaussianEval f l z) *
            ((List.range s).reverse.map (fun i =>
              (assignedStation c P Q (fun j => y (.inr j) k) i).map (gaussianEval f m z))).prod *
            R.map (gaussianEval f r z)) (y (.inl 1) k) (y (.inl 0) k) : SiteTensor s d t) := by
  intro f
  have order (M : ℕ → Matrix (Fin A × (I × H)) (Fin A × (I × H)) ℂ) (n : ℕ) :
      gaugeProduct M n = ((List.range n).reverse.map M).prod := by
    induction n with
    | zero => simp [gaugeProduct]
    | succ n ih => simp [gaugeProduct, List.range_succ, ih]
  simpa only [assignedChain, order, f] using
    weightedChain_eval (t := t) q (assignedStation c P Q) L R N l m r z hz b

end Q484.Tensor
