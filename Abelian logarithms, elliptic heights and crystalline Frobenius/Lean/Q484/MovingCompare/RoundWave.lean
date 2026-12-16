import Q484.MovingCompare.Build
import Q484.MovingCompare.RoundAssigned
import Q484.Upper.FactorData

namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {K J S C H : Type} [Fintype J] [Fintype C] [Fintype H] [DecidableEq C] [DecidableEq H]
  {s d : ℕ} (t a : ℕ) (label : J → (Fin s → Fin 2) → ℕ → S)
  (U : S → Matrix (C × H) (C × H) GaussianInt[X])
  (B : J → Matrix (EndIndex s d) (C × H) GaussianInt[X])
  (Y : J → Matrix (C × H) (EndIndex s d) GaussianInt[X])
  (q : K → J → GaussianInt[X])
  (dq : ∀ ξ i, (q ξ i).natDegree ≤ 2*a)
  (dU : ∀ z, entryDegreeLE (U z) (2*(a+a)))
  (dB : ∀ i, entryDegreeLE (B i) (2*a))
  (dY : ∀ i, entryDegreeLE (Y i) (2*a))

def roundWave (dq : ∀ ξ i, (q ξ i).natDegree ≤ 2*a)
    (dU : ∀ z, entryDegreeLE (U z) (2*(a+a)))
    (dB : ∀ i, entryDegreeLE (B i) (2*a))
    (dY : ∀ i, entryDegreeLE (Y i) (2*a)) : Wave s d t (a+t*(a+s*(a+a)+a)) q where
  C := fun _ => C
  H := fun _ => H
  M := fun _ i w j => U (label i w j)
  A := fun _ => B
  B := fun _ => Y
  n := fun _ => 2*a
  l := fun _ => 2*a
  m := fun _ => 2*(a+a)
  r := fun _ => 2*a
  hq := dq
  hM := fun _ i w j _ => dU (label i w j)
  hL := fun _ => dB
  hR := fun _ => dY
  degree := fun _ => le_of_eq (by ring)

theorem roundWave_poly (ξ : K) (i : J) :
    (roundWave t a label U B Y q dq dU dB dY).poly ξ i =
      weightedChain (q ξ i) (fun w j => U (label i w j)) (B i) (Y i) := rfl

theorem roundWave_factor (ξ : K) (i : J) (j : Fin (2*(a+t*(a+s*(a+a)+a))+1))
    (k : Bool) (r : Fin t × (Fin s ⊕ Bool)) :
    let ev := fun n => gaussianEval (if k then gaussianPlus else gaussianMinus) n
      (laurentNodes (a+t*(a+s*(a+a)+a)) j)
    (roundWave t a label U B Y q dq dU dB dY).factor ξ i j k r =
      chainFactor (fun w h => (U (label i w h)).map (ev (2*(a+a))))
        ((Y i).map (ev (2*a))) ((B i).map (ev (2*a))) r.2 := rfl

theorem roundWave_node {A ρ N : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (c : Fin A → Matrix H H GaussianInt[X])
    (P : Matrix (Fin A × (I × H)) (Fin ρ) GaussianInt[X])
    (Q : Matrix (Fin ρ) (Fin A × (I × H)) GaussianInt[X])
    (j : Fin (2*N+1)) (k : Bool) :
    let ev := gaussianEval (if k then gaussianPlus else gaussianMinus) (2*(a+a))
      (laurentNodes N j)
    (assignedPolynomial c P Q).map ev =
      assignedBlocks (repeatedInput I (fun i => (c i).map ev)) + (P * Q).map ev ∧
    ((P * Q).map ev).rank ≤ ρ := by
  rw [two_mul (a+a)]
  exact assignedPolynomial_eval c P Q _ (a+a) (a+a) _ (laurentNodes_ne_zero N j)

end
end Q484.MovingCompare
