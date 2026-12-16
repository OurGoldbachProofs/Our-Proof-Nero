import Q484.HeightGrid.MarkWordError
import Q484.HeightGrid.MarkStation
namespace Q484.HeightGrid
open MvPolynomial Q484.Tensor
open scoped Classical
noncomputable section
variable {I J F X Y L W T V : Type} [Field F] [NumberField F]
    [Fintype X] [DecidableEq X] [Fintype T]
    {base N factor cut d e p q : ℕ} {A B : ℝ}

omit [Fintype X] [DecidableEq X] in
theorem MatrixExpansion.entry_bound {K : Type} [NormedField K] [IsUltrametricDist K]
    {c : I → F} {φ : MvPolynomial (MarkParam I J) F →+* K}
    {R : MarkParam I J → ℝ} {M : Matrix X Y K}
    (h : MatrixExpansion c φ R base N factor cut d p A M) (ha : 0 ≤ A)
    (i : X) (j : Y) : ‖M i j‖ ≤ A := by
  obtain ⟨_,P,hs,hl,_⟩ := h
  apply le_of_tendsto (hs i j).norm
  refine Filter.Eventually.of_forall fun s => ?_
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ha
  intro n _
  exact (hl i j n).trans (mul_le_of_le_one_right ha
    (pow_le_one₀ (by norm_num) (by norm_num)))

theorem MatrixExpansion.station_map_residual
    (places : Finset V) (c : I → F) (K : ↥places → Type) [∀ v, NormedField (K v)]
    [∀ v, CompleteSpace (K v)] [∀ v, IsUltrametricDist (K v)]
    (φ : ∀ v, MvPolynomial (MarkParam I J) F →+* K v)
    (R : ↥places → MarkParam I J → ℝ)
    (σ : ∀ v, F →+* K v) (z : F)
    (ops : L → Matrix X X F) (out : ∀ v, T → Matrix Y X (K v))
    (input : Matrix X Y F) (weights : ∀ v, T → K v)
    (left : Matrix Y X F)
    (hleft : ∀ v, (z • left).map (σ v) = ∑ t, weights v t • out v t)
    (words : W → List L) (length : ℕ) (hl : ∀ w, (words w).length ≤ length)
    (model : ∀ v, L → Matrix X X (K v))
    (δ : ℝ) (hd₀ : 0 ≤ δ) (hδ : δ ≤ A)
    (herr : ∀ v l i j, ‖σ v (ops l i j) - model v l i j‖ ≤ δ)
    (hw : ∀ v t, ‖weights v t‖ ≤ 1)
    (hp : ∀ v l, MatrixExpansion c (φ v) (R v) base N factor cut d p A (model v l))
    (ho : ∀ v t, MatrixExpansion c (φ v) (R v) base N factor cut e q B (out v t))
    (hi : ∀ v, MatrixExpansion c (φ v) (R v) base N factor cut e q B (input.map (σ v)))
    (hR : ∀ v i, 0 ≤ R v i) (hA : 1 ≤ A) (hB : 0 ≤ B) :
    ∃ U : Type, ∃ P : V → (W × Y) → Y → T → MarkSeries I J F U,
      (∀ (v : ↥places) i j, ‖σ v ((z • sliceMatrix ops words left input) i j) -
        ∑ t, (∑' h, φ v ((P v.val i j t).layer c h)) * weights v t‖ ≤ B * (δ * A^length * B)) ∧
      (∀ (v : ↥places) i j t h, ∀ b ∈ (P v.val i j t).terms h,
        ‖φ v ((P v.val i j t).jet h b)‖ * ∏ l, R v ((P v.val i j t).index h b l) ≤ B*(A^length*B)) ∧
      (∀ v ∈ places, ∀ i j t h, h ≤ cut → ∀ b ∈ (P v i j t).terms h,
        ((P v i j t).jet h b).totalDegree ≤ e+(length*d+e)) ∧
      (∀ v ∈ places, ∀ i j t, (P v i j t).integralTerms c base N factor cut (e+(length*d+e)) (q+(length*p+q))) := by
  obtain ⟨U,P,hs,hg,hd,hI⟩ := MatrixExpansion.station places c K φ R
    model out (fun v => input.map (σ v)) weights
    (fun v => (z • left).map (σ v)) hleft words length hl hp ho hi hR hA hB
  refine ⟨U,P,?_,hg,hd,hI⟩
  intro v i j
  have he : z • sliceMatrix ops words left input = sliceMatrix ops words (z • left) input := by
    ext i j : 1
    simp only [sliceMatrix, Matrix.of_apply, Matrix.smul_apply, Matrix.smul_mul]
  rw [he]
  change ‖((sliceMatrix ops words (z • left) input).map (σ v)) i j - _‖ ≤ _
  rw [sliceMatrix_map, ← hs v i j]
  have hm := fun l => (hp v l).entry_bound (zero_le_one.trans hA)
  have hL (i : Y) (j : X) : ‖((z • left).map (σ v)) i j‖ ≤ B := by
    rw [hleft, Matrix.sum_apply]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB
    intro t _
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw v t)).trans
      ((ho v t).entry_bound hB i j)
  have hb (l : L) (i j : X) : ‖((ops l).map (σ v)) i j‖ ≤ A := by
    change ‖σ v (ops l i j)‖ ≤ A
    exact (le_of_eq (congrArg norm (sub_add_cancel (σ v (ops l i j)) (model v l i j)).symm)).trans
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((herr v l i j).trans hδ) (hm l i j)))
  exact mark_slice_error words length hl hA hd₀ hb hm (herr v) hB
    (out := (z • left).map (σ v)) (input := input.map (σ v)) hL ((hi v).entry_bound hB) i j

end
end Q484.HeightGrid
