import Q484.HeightGrid.MarkStationDirection
import Q484.HeightGrid.SeriesExclusion
import Q484.HeightGrid.SeriesCut
namespace Q484.HeightGrid
open MvPolynomial Q484.Tensor Q484.Crystal Q484.Readout
open scoped Classical
noncomputable section
variable {I J F X Y L W V : Type} [Field F] [NumberField F]
    [Fintype X] [DecidableEq X] [Finite I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    {base N factor cut d e p q : ℕ} {A B : ℝ}

theorem MatrixExpansion.station_precision (r : ℕ)
    (places : Finset V) (c : I → F) (K : ↥places → Type) [∀ v, NormedField (K v)]
    [∀ v, CharZero (K v)] [∀ v, CompleteSpace (K v)] [∀ v, IsUltrametricDist (K v)]
    (φ : ∀ v, MvPolynomial (MarkParam I J) F →+* K v)
    (R : ↥places → MarkParam I J → ℝ)
    (σ : ∀ v, F →+* K v) (z : F)
    (ops : L → Matrix X X F) (out : ∀ v, Word I J r → Matrix Y X (K v))
    (input : Matrix X Y F)
    (left : Matrix Y X F)
    (hleft : ∀ v, (z • left).map (σ v) = ∑ t, pureCoordinates (2*r) (direction I J (K v)) t • out v t)
    (words : W → List L) (length : ℕ) (hl : ∀ w, (words w).length ≤ length)
    (model : ∀ v, L → Matrix X X (K v))
    (height b : ℝ) (t : ℕ) (hb : 0 ≤ b)
    (herr : ∀ v l i j, ‖σ v (ops l i j) - model v l i j‖ ≤ (2 : ℝ)^(-41 * markedPrecision height b t))
    (hβ : B*(A^length*B) ≤ (2 : ℝ)^b)
    (hp : ∀ v l, MatrixExpansion c (φ v) (R v) base N factor cut d p A (model v l))
    (ho : ∀ v t, MatrixExpansion c (φ v) (R v) base N factor cut e q B (out v t))
    (hi : ∀ v, MatrixExpansion c (φ v) (R v) base N factor cut e q B (input.map (σ v)))
    (hR : ∀ v i, 0 ≤ R v i) (hA : 1 ≤ A) (hB : 0 ≤ B) :
    ∃ U : Type, ∃ P : V → (W × Y) → Y → Word I J r → MarkSeries I J F U,
      (∀ (v : ↥places) i j, ‖σ v ((z • sliceMatrix ops words left input) i j) -
        ∑ t, (∑' h, φ v ((P v.val i j t).layer c h)) * pureCoordinates (2*r) (direction I J (K v)) t‖ ≤ (2 : ℝ)^(-40 * markedPrecision height b t)) ∧
      (∀ (v : ↥places) i j t h, ∀ u ∈ (P v.val i j t).terms h,
        ‖φ v ((P v.val i j t).jet h u)‖ * ∏ l, R v ((P v.val i j t).index h u l) ≤ (2 : ℝ)^b) ∧
      (∀ v ∈ places, ∀ i j t h, h ≤ cut → ∀ b ∈ (P v i j t).terms h,
        ((P v i j t).jet h b).totalDegree ≤ e+(length*d+e)) ∧
      (∀ v ∈ places, ∀ i j t, (P v i j t).integralTerms c base N factor cut (e+(length*d+e)) (q+(length*p+q))) := by
  have hp₀ : b ≤ markedPrecision height b t := le_max_left _ _
  have hδ : (2 : ℝ)^(-41 * markedPrecision height b t) ≤ A := by
    refine le_trans ?_ hA
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hε : (2 : ℝ)^(-41 * markedPrecision height b t) * (2 : ℝ)^b ≤
      (2 : ℝ)^(-40 * markedPrecision height b t) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  exact MatrixExpansion.station_direction r places c K φ R σ z ops out input left hleft
    words length hl model ((2 : ℝ)^(-41 * markedPrecision height b t)) (by positivity) hδ herr _ _ hβ hε hp ho hi hR hA hB

end
end Q484.HeightGrid
