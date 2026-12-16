import Q484.HeightGrid.MarkStation
namespace Q484.HeightGrid
open MvPolynomial Q484.Tensor
open scoped Classical
noncomputable section
variable {I J F X Y L W T V : Type} [Field F] [NumberField F]
    [Fintype X] [DecidableEq X] [Fintype T]
    {base N factor cut d e p q : ℕ} {A B : ℝ}

theorem MatrixExpansion.station_map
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
    (hp : ∀ v l, MatrixExpansion c (φ v) (R v) base N factor cut d p A ((ops l).map (σ v)))
    (ho : ∀ v t, MatrixExpansion c (φ v) (R v) base N factor cut e q B (out v t))
    (hi : ∀ v, MatrixExpansion c (φ v) (R v) base N factor cut e q B (input.map (σ v)))
    (hR : ∀ v i, 0 ≤ R v i) (hA : 1 ≤ A) (hB : 0 ≤ B) :
    ∃ U : Type, ∃ P : V → (W × Y) → Y → T → MarkSeries I J F U,
      (∀ (v : ↥places) i j, σ v ((z • sliceMatrix ops words left input) i j) =
        ∑ t, (∑' h, φ v ((P v.val i j t).layer c h)) * weights v t) ∧
      (∀ (v : ↥places) i j t h, ∀ b ∈ (P v.val i j t).terms h,
        ‖φ v ((P v.val i j t).jet h b)‖ * ∏ l, R v ((P v.val i j t).index h b l) ≤ B*(A^length*B)) ∧
      (∀ v ∈ places, ∀ i j t h, h ≤ cut → ∀ b ∈ (P v i j t).terms h,
        ((P v i j t).jet h b).totalDegree ≤ e+(length*d+e)) ∧
      (∀ v ∈ places, ∀ i j t, (P v i j t).integralTerms c base N factor cut (e+(length*d+e)) (q+(length*p+q))) := by
  obtain ⟨U,P,hs,hg,hd,hI⟩ := MatrixExpansion.station places c K φ R
    (fun v l => (ops l).map (σ v)) out (fun v => input.map (σ v)) weights
    (fun v => (z • left).map (σ v)) hleft words length hl hp ho hi hR hA hB
  refine ⟨U,P,?_,hg,hd,hI⟩
  intro v i j
  have he : z • sliceMatrix ops words left input = sliceMatrix ops words (z • left) input := by
    ext i j : 1
    simp only [sliceMatrix, Matrix.of_apply, Matrix.smul_apply, Matrix.smul_mul]
  rw [he]
  change ((sliceMatrix ops words (z • left) input).map (σ v)) i j = _
  rw [sliceMatrix_map]
  exact hs v i j

end
end Q484.HeightGrid
