import Q484.HeightGrid.MarkSlice

namespace Q484.HeightGrid
open MvPolynomial Q484.Tensor
open scoped Classical
noncomputable section
variable {I J F K X Y L W T : Type} [Field F] [NumberField F]
    [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [Fintype X] [DecidableEq X] [Fintype T]
    {c : I → F} {φ : MvPolynomial (MarkParam I J) F →+* K} {R : MarkParam I J → ℝ}
    {base N factor cut d e p q : ℕ} {A B : ℝ}

theorem MatrixExpansion.slice_contract
    {ops : L → Matrix X X K} {out : T → Matrix Y X K} {input : Matrix X Y K}
    (weights : T → K) (left : Matrix Y X K)
    (hleft : left = ∑ t, weights t • out t)
    (words : W → List L) (length : ℕ) (hl : ∀ w, (words w).length ≤ length)
    (hp : ∀ l, MatrixExpansion c φ R base N factor cut d p A (ops l))
    (ho : ∀ t, MatrixExpansion c φ R base N factor cut e q B (out t))
    (hi : MatrixExpansion c φ R base N factor cut e q B input)
    (hR : ∀ i, 0 ≤ R i) (hA : 1 ≤ A) (hB : 0 ≤ B) :
    ∃ U : Type, ∃ P : (W × Y) → Y → T → MarkSeries I J F U,
      (∀ i j, sliceMatrix ops words left input i j =
        ∑ t, (∑' h, φ ((P i j t).layer c h)) * weights t) ∧
      (∀ i j t h, ∀ b ∈ (P i j t).terms h, ‖φ ((P i j t).jet h b)‖ *
        ∏ l, R ((P i j t).index h b l) ≤ B*(A^length*B)) ∧
      (∀ i j t h, h ≤ cut → ∀ b ∈ (P i j t).terms h,
        ((P i j t).jet h b).totalDegree ≤ e+(length*d+e)) ∧
      (∀ i j t, (P i j t).integralTerms c base N factor cut (e+(length*d+e)) (q+(length*p+q))) := by
  have h (t : T) := MatrixExpansion.slice words length hl hp (ho t) hi hR hA hB
  choose U Q hs hnorm hg hd hI using h
  let S := fun i j t => Q t i j
  refine ⟨Σ t, U t,fun i j t => MarkSeries.tagged (T := U) (S i j) t,?_,?_,?_,?_⟩
  · intro i j
    rw [hleft]
    simp only [sliceMatrix, Matrix.of_apply, Matrix.sum_mul, Matrix.sum_apply, Matrix.smul_mul,
      Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl ?_
    intro t _
    simp only [MarkSeries.tagged_layer]
    rw [mul_comm]
    exact congrArg (fun z => z * weights t) (hs t i j).tsum_eq.symm
  · intro i j t h
    exact MarkSeries.tagged_gauss (T := U) (S i j) t φ R (hg t i j h)
  · intro i j t h hh
    exact MarkSeries.tagged_degree (T := U) (S i j) t (hd t i j h hh)
  · intro i j t
    exact (MarkSeries.tagged_integral (T := U) (S i j) t (hI t i j)).toIntegral

end
end Q484.HeightGrid
