import Q484.Height.MarkedCriterion
import Q484.Readout.JetSample

namespace Q484.HeightGrid
open Q484.Crystal Matrix
noncomputable section
variable {I J K : Type} [CommRing K]
abbrev MarkParam (I J : Type) := MarkIndex I J ⊕ I
def projectMarks {R : Type} (x : MarkParam I J → R) : MarkIndex I J → R := fun i => x (.inl i)
variable (row col : J → I) (z : MarkParam I J → K)

/-- The central rows before the scalar column is added. -/
def cross (s : Finset J) [DecidableEq J] (w : Col I J → K) : Col I J → K
  | .center j => w (.center j) + if j ∈ s then
      -z (.inr (col j)) * w (.log (row j) 0) +
       z (.inl (.inl (col j,0))) * w (.log (row j) 1) else 0
  | i => w i

def shift : Col I J → K
  | .log i a => z (.inl (.inl (i,a)))
  | .center j => z (.inl (.inr j))
  | _ => 0

variable [Fintype (Col I J)] [DecidableEq (Col I J)]

def crossMatrix [DecidableEq J] (s : Finset J) : Matrix (Col I J) (Col I J) K :=
  Matrix.of fun i j => cross row col z s (Pi.single j 1) i

theorem cross_det [DecidableEq J] (s : Finset J) :
    (crossMatrix row col z s).det = 1 := by
  induction s using Finset.induction_on with
  | empty =>
    have h : crossMatrix row col z ∅ = 1 := by
      ext i j
      cases i <;> simp [crossMatrix, cross, Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [h, Matrix.det_one]
  | @insert j s hj ih =>
    let B := crossMatrix row col z s
    let c : Col I J → K := Pi.single (.center j) (-z (.inr (col j)))
    let d : Col I J → K := Pi.single (.center j) (z (.inl (.inl (col j,0))))
    let A := Matrix.of fun i k => B i k + c i * B (.log (row j) 0) k
    have hA : A.det = B.det := by
      refine Matrix.det_eq_of_forall_row_eq_smul_add_const c (.log (row j) 0) ?_ ?_
      · simp [c, Pi.single_apply]
      · intro i k
        simp [A, add_comm]
    refine Eq.trans ?_ (hA.trans ih)
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const d (.log (row j) 1) ?_ ?_
    · simp [d, Pi.single_apply]
    intro i k
    cases i with
    | center l =>
      by_cases h : l = j
      · subst l
        simp [A, B, c, d, crossMatrix, cross, Pi.single_apply, hj] <;> ring
      · simp [A, B, c, d, crossMatrix, cross, Pi.single_apply, h]
    | _ => simp [A, B, c, d, crossMatrix, cross, Pi.single_apply]

variable [Fintype J] [DecidableEq J]

def shearLinear : (Col I J → K) →ₗ[K] (Col I J → K) where
  toFun w i := cross row col z Finset.univ w i + shift z i * w .scalar
  map_add' v w := by
    funext i
    cases i <;> simp [cross] <;> ring
  map_smul' a w := by
    funext i
    cases i <;> simp [cross] <;> ring

def shearMatrix := LinearMap.toMatrix' (shearLinear row col z)

theorem shear_det : (shearMatrix row col z).det = 1 := by
  refine Eq.trans ?_ (cross_det row col z Finset.univ)
  refine Matrix.det_eq_of_forall_row_eq_smul_add_const (shift z) .scalar rfl ?_
  intro i j
  rw [shearMatrix, LinearMap.toMatrix'_apply]
  change cross row col z Finset.univ (Pi.single j 1) i +
    shift z i * (Pi.single j (1 : K) : Col I J → K) .scalar = _
  simp [crossMatrix, cross, add_comm]

theorem shear_direction {L : Type} [Field L] (x : MarkParam I J → L) :
    shearMatrix row col x *ᵥ rawFrame 1 1 0 = rawFrame 1 1 (projectMarks x) := by
  rw [shearMatrix, LinearMap.toMatrix'_mulVec]
  funext i
  change cross row col x Finset.univ (rawFrame 1 1 0) i +
    shift x i * rawFrame 1 1 0 .scalar = _
  cases i <;> simp [cross, shift, rawFrame, projectMarks]

end
end Q484.HeightGrid

