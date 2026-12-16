import Q484.HeightGrid.MarkMatrix

namespace Q484.HeightGrid
open MvPolynomial
open scoped Classical
noncomputable section
variable {I J F K X Y L : Type} [Field F] [NumberField F]
    [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [Fintype X] [DecidableEq X]

def MatrixExpansion (c : I → F) (φ : MvPolynomial (MarkParam I J) F →+* K)
    (R : MarkParam I J → ℝ) (base N factor cut deg jet : ℕ) (B : ℝ)
    (M : Matrix X Y K) : Prop :=
  ∃ T : Type, ∃ P : X → Y → MarkSeries I J F T,
    (∀ i j, HasSum (fun h => φ ((P i j).layer c h)) (M i j)) ∧
    (∀ i j h, ‖φ ((P i j).layer c h)‖ ≤ B * (1/2 : ℝ)^h) ∧
    (∀ i j h, ∀ t ∈ (P i j).terms h,
      ‖φ ((P i j).jet h t)‖ * ∏ l, R ((P i j).index h t l) ≤ B) ∧
    (∀ i j h, h ≤ cut → ∀ t ∈ (P i j).terms h, ((P i j).jet h t).totalDegree ≤ deg) ∧
    (∀ i j, (P i j).layerIntegral c base N factor cut deg jet)

variable {c : I → F} {φ : MvPolynomial (MarkParam I J) F →+* K} {R : MarkParam I J → ℝ}
    {base N factor cut d e p q : ℕ} {A B : ℝ}

theorem MatrixExpansion.mul {Z : Type} {M : Matrix Z X K} {D : Matrix X Y K}
    (hp : MatrixExpansion c φ R base N factor cut d p A M)
    (hq : MatrixExpansion c φ R base N factor cut e q B D)
    (hR : ∀ i, 0 ≤ R i) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    MatrixExpansion c φ R base N factor cut (d+e) (p+q) (A*B) (M*D) := by
  obtain ⟨T,P,hp,hP,hg,hd,hi⟩ := hp
  obtain ⟨U,Q,hq,hQ,hg',hd',hi'⟩ := hq
  refine ⟨_,MarkSeries.matrixMul P Q,
    MarkSeries.matrixMul_hasSum P Q c φ M D hp hq hP hQ,?_,
    MarkSeries.matrixMul_gauss P Q φ R hR hg hg',
    MarkSeries.matrixMul_degree P Q hd hd',
    MarkSeries.matrixMul_integral P Q hi hi'⟩
  intro i j h
  unfold MarkSeries.matrixMul
  rw [MarkSeries.sum_layer, map_sum]
  generalize (Finset.univ : Finset X) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, norm_zero]; positivity
  | @insert y s hy ih =>
    rw [Finset.sum_insert hy]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      ((MarkSeries.multiply_sum (P i y) (Q y j) c φ (hp i y) (hq y j)
        (hP i y) (hQ y j)).2 h) ih)

theorem MatrixExpansion.word {M : L → Matrix X X K} {D : Matrix X Y K}
    (hp : ∀ l, MatrixExpansion c φ R base N factor cut d p A (M l))
    (hq : MatrixExpansion c φ R base N factor cut e q B D)
    (hR : ∀ i, 0 ≤ R i) (hA : 0 ≤ A) (hB : 0 ≤ B) (w : List L) :
    MatrixExpansion c φ R base N factor cut (w.length*d+e) (w.length*p+q)
      (A^w.length*B) ((w.map M).prod * D) := by
  induction w with
  | nil => simpa using hq
  | cons l w ih =>
    simp only [List.length_cons, List.map_cons, List.prod_cons, Matrix.mul_assoc]
    rw [Nat.succ_mul, Nat.succ_mul, pow_succ']
    rw [show w.length*d+d+e = d+(w.length*d+e) by omega,
        show w.length*p+p+q = p+(w.length*p+q) by omega, mul_assoc]
    exact (hp l).mul ih hR hA (by positivity)

end
end Q484.HeightGrid
