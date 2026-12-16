import Q484.Crystal.Columns
import Q484.Crystal.Unipotent

namespace Q484.Crystal
open MvPolynomial
noncomputable section

variable {K ι κ : Type*} [Field K]

private def entryDegree (n : ℕ) (f : (Fin 5 → K) → K) : Prop :=
  ∃ P : MvPolynomial (Fin 5) K, P.totalDegree ≤ n ∧ ∀ z, eval z P = f z

private theorem constantDegree (n : ℕ) (a : K) :
    entryDegree n (fun _ => a) :=
  ⟨C a, by simp, fun z => by simp⟩

private theorem variableDegree (i : Fin 5) :
    entryDegree 1 (fun z : Fin 5 → K => z i) :=
  ⟨X i, by simp, fun z => by simp⟩

private def matrixDegree (n : ℕ) (M : (Fin 5 → K) → Matrix (Fin 2) (Fin 2) K) :=
  ∀ i j, entryDegree n (fun z => M z i j)

private theorem matrixProductDegree {m n : ℕ}
    {M N : (Fin 5 → K) → Matrix (Fin 2) (Fin 2) K}
    (hM : matrixDegree m M) (hN : matrixDegree n N) :
    matrixDegree (m+n) (fun z => M z * N z) := by
  intro i j
  obtain ⟨p, hp, ep⟩ := hM i 0
  obtain ⟨q, hq, eq⟩ := hN 0 j
  obtain ⟨r, hr, er⟩ := hM i 1
  obtain ⟨s, hs, es⟩ := hN 1 j
  refine ⟨p*q + r*s, (totalDegree_add _ _).trans (max_le
    ((totalDegree_mul _ _).trans (Nat.add_le_add hp hq))
    ((totalDegree_mul _ _).trans (Nat.add_le_add hr hs))), ?_⟩
  intro z
  simp only [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, ep, eq, er, es]

private theorem upperDegree (i : Fin 5) :
    matrixDegree 1 (fun z : Fin 5 → K => upperShear (z i)) := by
  intro a b
  fin_cases a <;> fin_cases b <;>
    first | exact variableDegree i | exact constantDegree 1 0 | exact constantDegree 1 1

private theorem lowerDegree (i : Fin 5) :
    matrixDegree 1 (fun z : Fin 5 → K => lowerShear (z i)) := by
  intro a b
  fin_cases a <;> fin_cases b <;>
    first | exact variableDegree i | exact constantDegree 1 0 | exact constantDegree 1 1

theorem fiveShears_degree (K : Type*) [Field K] (i j : Fin 2) :
    ∃ P : MvPolynomial (Fin 5) K, P.totalDegree ≤ 5 ∧ ∀ z, eval z P = fiveShears z i j :=
  matrixProductDegree (matrixProductDegree (matrixProductDegree
    (matrixProductDegree (upperDegree (K := K) 0) (lowerDegree 1)) (upperDegree 2))
    (lowerDegree 3)) (upperDegree 4) i j

open Classical in
def pureColMatrix (M : Matrix (Fin 2) (Fin 2) K) : Matrix (Col ι κ) (Col ι κ) K :=
  Matrix.of fun i j => match i, j with
    | .moving a b, .moving c d => if b = d then M a c else 0
    | _, _ => if i = j then 1 else 0

def shearColMatrix (z : Fin 5 → K) : Matrix (Col ι κ) (Col ι κ) K :=
  pureColMatrix (fiveShears z)

theorem pureColMatrix_unchanged [Fintype (Col ι κ)] (M : Matrix (Fin 2) (Fin 2) K)
    (x : Col ι κ → K) (i : Col ι κ) (hi : ∀ a b, i ≠ .moving a b) :
    (pureColMatrix M).mulVec x i = x i := by
  classical
  have he : ∀ j, pureColMatrix M i j = if i = j then 1 else 0 := by
    intro j
    cases i with
    | moving a b => exact (hi a b rfl).elim
    | _ => rfl
  simp [Matrix.mulVec, dotProduct, he]

theorem pureColMatrix_moving [Fintype (Col ι κ)] (M : Matrix (Fin 2) (Fin 2) K)
    (x : Col ι κ → K) (a b : Fin 2) :
    (pureColMatrix M).mulVec x (.moving a b) =
      M.mulVec (fun c => x (.moving c b)) a := by
  classical
  have he : ∀ j : Col ι κ, pureColMatrix M (.moving a b) j =
      (if Col.moving 0 b = j then M a 0 else 0) +
      (if Col.moving 1 b = j then M a 1 else 0) := by
    intro j
    cases j with
    | moving c d => fin_cases c <;> simp [pureColMatrix]
    | _ => simp [pureColMatrix]
  simp [Matrix.mulVec, dotProduct, he, add_mul, Finset.sum_add_distrib, Fin.sum_univ_two]

theorem shearColMatrix_degree (K : Type*) [Field K] (i j : Col ι κ) :
    ∃ P : MvPolynomial (Fin 5) K, P.totalDegree ≤ 5 ∧ ∀ z, eval z P = shearColMatrix z i j := by
  classical
  change entryDegree 5 (fun z : Fin 5 → K => shearColMatrix z i j)
  cases i <;> cases j <;> simp only [shearColMatrix, pureColMatrix, Matrix.of_apply]
  all_goals try exact constantDegree 5 _
  rename_i a b c d
  by_cases h : b = d
  · simp only [h, ↓reduceIte]
    exact fiveShears_degree K a c
  · simp only [h, ↓reduceIte]
    exact constantDegree 5 0

end
end Q484.Crystal
