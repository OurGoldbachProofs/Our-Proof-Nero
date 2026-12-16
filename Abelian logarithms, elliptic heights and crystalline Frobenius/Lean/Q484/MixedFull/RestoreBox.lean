import Q484.Arch.Frequency
import Q484.TraceNext.LiftCell

namespace Q484.Mixed
open Q484.Arch Q484.TraceNext Q484.Smooth
open scoped Classical
set_option maxHeartbeats 1400000

theorem operator_entry {X : Type} [Fintype X] [DecidableEq X] (A : Matrix X X ℂ) (i j : X) :
    ‖A i j‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) A
  let x : EuclideanSpace ℂ X := WithLp.toLp 2 (Pi.single j (1 : ℂ))
  have hx : ‖x‖ = 1 := by
    have he : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · simp [x]
      · intro a _ ha
        simp [x, Pi.single_apply,ha]
    nlinarith [norm_nonneg x]
  have row : (T x).ofLp i = A i j := by
    dsimp only [T]
    rw [Matrix.ofLp_toEuclideanCLM]
    simp [x, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← row]
  calc
    _ ≤ ‖T x‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.single_le_sum (fun l _ => sq_nonneg ‖(T x).ofLp l‖) (Finset.mem_univ i)
    _ ≤ ‖T‖ := by simpa only [hx, mul_one] using T.le_opNorm x

theorem restore_box {X I : Type} [Fintype X] [Fintype I] [DecidableEq X]
    (e : I ≃ X) (A E V U : Matrix X X ℂ) (B C : Matrix I I ℂ)
    (inv : V * U = 1)
    (cut : U.submatrix e id * (A-E) * V.submatrix id e = B+C) :
    ∃ L : Matrix X X ℂ, A - V * B.submatrix e.symm e.symm * U = L + E ∧
      L.rank ≤ C.rank := by
  let Y := V.submatrix id e
  let Z := U.submatrix e id
  have pair : Y * Z = 1 := by
    unfold Y Z
    rw [Matrix.submatrix_mul_equiv, inv]
    rfl
  have back : Y * (B+C) * Z = A-E := by
    rw [← cut]
    change Y * (Z * (A-E) * Y) * Z = A-E
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pair, Matrix.one_mul, Matrix.mul_assoc,
      pair, Matrix.mul_one]
  have main : Y * B * Z = V * B.submatrix e.symm e.symm * U := by
    have eq : B = (B.submatrix e.symm e.symm).submatrix e e := by
      ext i j
      simp
    conv => lhs; arg 1; arg 2; rw [eq]
    unfold Y Z
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    rfl
  rw [Matrix.mul_add, Matrix.add_mul, main] at back
  refine ⟨Y * C * Z,?_,(Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)⟩
  have ha := sub_eq_iff_eq_add.mp back.symm
  rw [ha]
  abel

theorem box_diameter {G : Type} {J d N L R : ℕ} [NeZero N]
    (q : G → Fin d → ZMod N) (e : G ≃ (Fin d → Fin N))
    (hq : ∀ g j, (e g j).val = (q g j).val)
    (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N)
    (x y : JetIndex d J × G)
    (h : frequencyBox L R (x.1,e x.2) = frequencyBox L R (y.1,e y.2)) (j : Fin d) :
    (singleFreq q x j - singleFreq q y j).natAbs ≤ 3 * (L * R ^ 40) := by
  have he := congrArg Prod.fst h
  change x.1 = y.1 at he
  have ha : axisLabel L R (e x.2 j) = axisLabel L R (e y.2 j) :=
    congrFun (congrArg Prod.snd h) j
  have a := (axis_partition hl hr hn).2.1 _ _ ha
  have b := (axis_partition hl hr hn).2.1 _ _ ha.symm
  rw [hq,hq] at a b
  unfold singleFreq
  rw [he]
  omega

end Q484.Mixed
