import Q484.HeightGrid.MarkSlice
namespace Q484.HeightGrid
open MvPolynomial Q484.Tensor
open scoped Classical
noncomputable section
variable {I J F X Y L W T V : Type} [Field F] [NumberField F]
    [Fintype X] [DecidableEq X] [Fintype T]
    {base N factor cut d e p q : ℕ} {A B : ℝ}

theorem MatrixExpansion.station
    (places : Finset V) (c : I → F) (K : ↥places → Type) [∀ v, NormedField (K v)]
    [∀ v, CompleteSpace (K v)] [∀ v, IsUltrametricDist (K v)]
    (φ : ∀ v, MvPolynomial (MarkParam I J) F →+* K v)
    (R : ↥places → MarkParam I J → ℝ)
    (ops : ∀ v, L → Matrix X X (K v)) (out : ∀ v, T → Matrix Y X (K v))
    (input : ∀ v, Matrix X Y (K v)) (weights : ∀ v, T → K v)
    (left : ∀ v, Matrix Y X (K v)) (hleft : ∀ v, left v = ∑ t, weights v t • out v t)
    (words : W → List L) (length : ℕ) (hl : ∀ w, (words w).length ≤ length)
    (hp : ∀ v l, MatrixExpansion c (φ v) (R v) base N factor cut d p A (ops v l))
    (ho : ∀ v t, MatrixExpansion c (φ v) (R v) base N factor cut e q B (out v t))
    (hi : ∀ v, MatrixExpansion c (φ v) (R v) base N factor cut e q B (input v))
    (hR : ∀ v i, 0 ≤ R v i) (hA : 1 ≤ A) (hB : 0 ≤ B) :
    ∃ U : Type, ∃ P : V → (W × Y) → Y → T → MarkSeries I J F U,
      (∀ (v : ↥places) i j, sliceMatrix (ops v) words (left v) (input v) i j =
        ∑ t, (∑' h, φ v ((P v.val i j t).layer c h)) * weights v t) ∧
      (∀ (v : ↥places) i j t h, ∀ b ∈ (P v.val i j t).terms h,
        ‖φ v ((P v.val i j t).jet h b)‖ * ∏ l, R v ((P v.val i j t).index h b l) ≤ B*(A^length*B)) ∧
      (∀ v ∈ places, ∀ i j t h, h ≤ cut → ∀ b ∈ (P v i j t).terms h,
        ((P v i j t).jet h b).totalDegree ≤ e+(length*d+e)) ∧
      (∀ v ∈ places, ∀ i j t, (P v i j t).integralTerms c base N factor cut (e+(length*d+e)) (q+(length*p+q))) := by
  obtain ⟨U,P,hs,_,hg,hd,hI⟩ := MatrixExpansion.uniform places c K φ R
    (fun v t => sliceMatrix (ops v) words (out v t) (input v))
    (fun v t => MatrixExpansion.slice words length hl (hp v) (ho v t) (hi v) (hR v) hA hB)
  refine ⟨U,P,?_,hg,hd,fun v hv i j t => (hI v hv i j t).toIntegral⟩
  intro v i j
  rw [hleft]
  simp only [sliceMatrix, Matrix.of_apply, Matrix.sum_mul, Matrix.sum_apply, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl ?_
  intro t _
  rw [mul_comm]
  exact congrArg (fun z => z * weights v t) (hs v i j t).tsum_eq.symm

end
end Q484.HeightGrid
