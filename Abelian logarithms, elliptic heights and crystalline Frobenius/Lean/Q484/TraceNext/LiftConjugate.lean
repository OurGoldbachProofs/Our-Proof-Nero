import Q484.TraceNext.LiftPassive
import Q484.Smooth.MultiJointLift
import Q484.Smooth.GlobalBlocks

namespace Q484.TraceNext
open Q484.Smooth Q484.Compression
open scoped Classical Kronecker

variable {I G F : Type} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
  [Fintype G] [DecidableEq G]

private theorem singleJoint (i : I) (M : Matrix F F ℂ) :
    liftOne (fun _ : I => F) i M =
      jointMatrix (fun j => if j = i then M else 1) := by
  ext x y : 1
  rw [liftOne_apply, jointMatrix, piMatrix_apply]
  by_cases h : ∀ j, j ≠ i → x j = y j
  · rw [if_pos h, Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      rw [if_neg hj, Matrix.one_apply, if_pos (h j hj)]
    · simp
  · rw [if_neg h]
    obtain ⟨j,hj'⟩ := not_forall.mp h
    obtain ⟨hj,hne⟩ := not_imp.mp hj'
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [if_neg hj, Matrix.one_apply, if_neg hne]

theorem liftJointConjugate (i : I) (U : I → Matrix G F ℂ)
    (V : I → Matrix F G ℂ) (M : Matrix F F ℂ)
    (hUV : ∀ j, j ≠ i → U j * V j = 1) :
    jointMatrix U * liftOne (fun _ : I => F) i M * jointMatrix V =
      liftOne (fun _ : I => G) i (U i * M * V i) := by
  rw [singleJoint, singleJoint]
  unfold jointMatrix
  rw [piMatrix_mul, piMatrix_mul]
  congr 1
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [hj,hUV j hj]

private theorem shiftKron (T : Type) [DecidableEq T] (M : Matrix F F ℂ) :
    registerShift T M = (1 : Matrix T T ℂ) ⊗ₖ M := by
  ext ⟨a,x⟩ ⟨b,y⟩ : 1
  by_cases h : a = b <;> simp [registerShift, Matrix.kronecker_apply, Matrix.one_apply,h]

variable (T Y : Type) [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]
  {d J : ℕ}

set_option maxHeartbeats 3000000 in
theorem liftConjugate (i : I) (U : I → Matrix (JetIndex d J × G) F ℂ)
    (V : I → Matrix F (JetIndex d J × G) ℂ) (M : Matrix F F ℂ)
    (hUV : ∀ j, j ≠ i → U j * V j = 1) :
    globalBlocksC Y (multiJointC T U) *
      registerShift T (registerShift Y (liftOne (fun _ : I => F) i M)) *
      globalBlocksD Y (multiJointD T V) =
      originalShift T Y i (U i * M * V i) := by
  let e := originalEquiv T Y I G (JetIndex d J)
  let P := (1 : Matrix T T ℂ) ⊗ₖ ((1 : Matrix Y Y ℂ) ⊗ₖ jointMatrix U)
  let Q := (1 : Matrix T T ℂ) ⊗ₖ ((1 : Matrix Y Y ℂ) ⊗ₖ jointMatrix V)
  have hP : globalBlocksC Y (multiJointC T U) = P.submatrix e id := by
    ext ⟨y,⟨t,g⟩,a⟩ ⟨s,z,f⟩ : 1
    by_cases hy : y = z <;> by_cases ht : t = s <;>
      simp [P,e,originalEquiv,globalBlocksC,globalBlocksIndex,multiJointC,
        multiJointRows,Matrix.blockDiagonal_apply,Matrix.kronecker_apply,
        Matrix.one_apply,hy,ht]
  have hQ : globalBlocksD Y (multiJointD T V) = Q.submatrix id e := by
    ext ⟨s,z,f⟩ ⟨y,⟨t,g⟩,a⟩ : 1
    by_cases hy : z = y <;> by_cases ht : s = t <;>
      simp [Q,e,originalEquiv,globalBlocksD,globalBlocksIndex,multiJointD,
        multiJointRows,Matrix.blockDiagonal_apply,Matrix.kronecker_apply,
        Matrix.one_apply,hy,ht]
  rw [hP,hQ]
  unfold originalShift
  rw [shiftKron T,shiftKron Y,shiftKron T,shiftKron Y]
  let Z := (1 : Matrix T T ℂ) ⊗ₖ ((1 : Matrix Y Y ℂ) ⊗ₖ
    liftOne (fun _ : I => F) i M)
  have he : P * Z * Q = (1 : Matrix T T ℂ) ⊗ₖ ((1 : Matrix Y Y ℂ) ⊗ₖ
      liftOne (fun _ : I => JetIndex d J × G) i (U i * M * V i)) := by
    unfold P Z Q
    rw [kron_transport,kron_transport,liftJointConjugate i U V M hUV]
    simp
  rw [← he]
  rfl

end Q484.TraceNext
