import Q484.HeightGrid.MarkStationResidual
import Q484.HeightGrid.SeriesCut
namespace Q484.HeightGrid
open MvPolynomial Q484.Tensor Q484.Crystal Q484.Readout
open scoped Classical
noncomputable section
variable {I J F X Y L W V : Type} [Field F] [NumberField F]
    [Fintype X] [DecidableEq X] [Finite I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    {base N factor cut d e p q : ℕ} {A B : ℝ}

theorem MatrixExpansion.station_direction (r : ℕ)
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
    (δ : ℝ) (hd₀ : 0 ≤ δ) (hδ : δ ≤ A)
    (herr : ∀ v l i j, ‖σ v (ops l i j) - model v l i j‖ ≤ δ)
    (β ε : ℝ) (hβ : B*(A^length*B) ≤ β) (hε : δ*β ≤ ε)
    (hp : ∀ v l, MatrixExpansion c (φ v) (R v) base N factor cut d p A (model v l))
    (ho : ∀ v t, MatrixExpansion c (φ v) (R v) base N factor cut e q B (out v t))
    (hi : ∀ v, MatrixExpansion c (φ v) (R v) base N factor cut e q B (input.map (σ v)))
    (hR : ∀ v i, 0 ≤ R v i) (hA : 1 ≤ A) (hB : 0 ≤ B) :
    ∃ U : Type, ∃ P : V → (W × Y) → Y → Word I J r → MarkSeries I J F U,
      (∀ (v : ↥places) i j, ‖σ v ((z • sliceMatrix ops words left input) i j) -
        ∑ t, (∑' h, φ v ((P v.val i j t).layer c h)) * pureCoordinates (2*r) (direction I J (K v)) t‖ ≤ ε) ∧
      (∀ (v : ↥places) i j t h, ∀ b ∈ (P v.val i j t).terms h,
        ‖φ v ((P v.val i j t).jet h b)‖ * ∏ l, R v ((P v.val i j t).index h b l) ≤ β) ∧
      (∀ v ∈ places, ∀ i j t h, h ≤ cut → ∀ b ∈ (P v i j t).terms h,
        ((P v i j t).jet h b).totalDegree ≤ e+(length*d+e)) ∧
      (∀ v ∈ places, ∀ i j t, (P v i j t).integralTerms c base N factor cut (e+(length*d+e)) (q+(length*p+q))) := by
  obtain ⟨U,P,hs,hg,hdeg,hint⟩ := MatrixExpansion.station_map_residual places c K φ R σ z
    ops out input (fun v t => pureCoordinates (2*r) (direction I J (K v)) t)
    left hleft words length hl model δ hd₀ hδ herr (fun v t => direction_norm r t) hp ho hi hR hA hB
  refine ⟨U,P,?_,fun v i j t h b hb => (hg v i j t h b hb).trans hβ,hdeg,hint⟩
  intro v i j
  refine (hs v i j).trans ?_
  calc
    _ = δ * (B*(A^length*B)) := by ring
    _ ≤ δ * β := mul_le_mul_of_nonneg_left hβ hd₀
    _ ≤ ε := hε

end
end Q484.HeightGrid
