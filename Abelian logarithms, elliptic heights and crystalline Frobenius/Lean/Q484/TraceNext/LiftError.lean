import Q484.Corners.Lift

namespace Q484.TraceNext
open Q484.Compression Q484.Corners

private theorem liftMulEntry {X Y Z : Type*} [Fintype X]
    (A : Matrix Y X ℂ) (B : Matrix X Z ℂ) {a b : ℝ}
    (ha : ∀ i j, ‖A i j‖ ≤ a) (hb : ∀ i j, ‖B i j‖ ≤ b) (i : Y) (j : Z) :
    ‖(A * B) i j‖ ≤ (Fintype.card X : ℝ) * (a * b) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have h (x : X) : ‖A i x * B x j‖ ≤ a * b := by
    rw [norm_mul]
    exact mul_le_mul (ha i x) (hb x j) (norm_nonneg _) ((norm_nonneg _).trans (ha i x))
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (f := fun x => ‖A i x * B x j‖) (g := fun _ => a * b) (fun x _ => h x)

private theorem liftRegisterEntry (T : Type*) [DecidableEq T] {I : Type*}
    (E : Matrix I I ℂ) {ε : ℝ} (hε : 0 ≤ ε) (hE : ∀ i j, ‖E i j‖ ≤ ε) :
    ∀ i j, ‖registerShift T E i j‖ ≤ ε := by
  intro i j
  simp only [registerShift, Matrix.of_apply]
  split
  · exact hE _ _
  · simpa using hε

variable (T Y : Type*) [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]
    {I W X : Type*} [Fintype I] (g : I → W)
    (U : Matrix X (T × Y × I) ℂ) (V : Matrix (T × Y × I) X ℂ)

theorem liftError (E : Matrix W W ℂ) {ε u v : ℝ}
    (hε : 0 ≤ ε) (hU : ∀ i j, ‖U i j‖ ≤ u) (hV : ∀ i j, ‖V i j‖ ≤ v)
    (hE : ∀ i j, ‖E i j‖ ≤ ε) (i j : X) :
    ‖(U * registerShift T (registerShift Y (E.submatrix g g)) * V) i j‖ ≤
      (Fintype.card (T × Y × I) : ℝ)^2 * u * v * ε := by
  have h := liftRegisterEntry Y (E.submatrix g g) hε (fun a b => hE (g a) (g b))
  have h' := liftRegisterEntry T _ hε h
  exact (liftMulEntry _ V (liftMulEntry U _ hU h') hV i j).trans_eq (by ring)

private theorem liftRegisterRank (A : Matrix I I ℂ) :
    (registerShift T A).rank ≤ Fintype.card T * A.rank := by
  have h : registerShift T (0 : Matrix I I ℂ) = 0 := by
    ext i j : 1
    simp [registerShift]
  simpa only [h, sub_zero] using registerShift_rank_sub T A 0

/-- A decomposition in the active register lifts through the same two passive
registers and the same changes of basis as the ideal letter. -/
theorem liftErrorSplit [Fintype W] [Fintype X] (Z A L E : Matrix W W ℂ)
    {ε u v : ℝ} (hε : 0 ≤ ε) (hU : ∀ i j, ‖U i j‖ ≤ u) (hV : ∀ i j, ‖V i j‖ ≤ v)
    (hZ : Z - A = L + E) (hE : ∀ i j, ‖E i j‖ ≤ ε) :
    ∃ L₀ E₀ : Matrix X X ℂ,
      U * registerShift T (registerShift Y (Z.submatrix g g)) * V -
      U * registerShift T (registerShift Y (A.submatrix g g)) * V = L₀ + E₀ ∧
      L₀.rank ≤ Fintype.card T * (Fintype.card Y * L.rank) ∧
      ∀ i j, ‖E₀ i j‖ ≤ (Fintype.card (T × Y × I) : ℝ)^2 * u * v * ε := by
  let F := fun B : Matrix W W ℂ => registerShift T (registerShift Y (B.submatrix g g))
  have he : F Z - F A = F L + F E := by
    ext a b : 1
    have hp := congrArg (fun M : Matrix W W ℂ => M (g a.2.2) (g b.2.2)) hZ
    by_cases ht : a.1 = b.1 <;> by_cases hy : a.2.1 = b.2.1 <;>
      simp [F, registerShift, ht, hy] at hp ⊢
    exact hp
  refine ⟨U * F L * V, U * F E * V, ?_, ?_, liftError T Y g U V E hε hU hV hE⟩
  · change U * F Z * V - U * F A * V = _
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, he, Matrix.mul_add, Matrix.add_mul]
  · refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
    exact (liftRegisterRank T _).trans (Nat.mul_le_mul_left _
      ((liftRegisterRank Y _).trans (Nat.mul_le_mul_left _ (Matrix.rank_submatrix_le _ _ _))))

end Q484.TraceNext
