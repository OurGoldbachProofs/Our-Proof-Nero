import Q484.Quant.StationCoordinate
import Q484.Quant.SmallDisc
import Q484.Tensor.PathValues

namespace Q484.Quant
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout MvPolynomial
open scoped Classical

variable {H m N s t : ℕ} {V F K R : Type}

noncomputable def stationMatrix
    (M : Matrix (sliceWords m s × sliceEndpoint H m N s) (sliceEndpoint H m N s) R) :
    Matrix (Fin 3 → Fin (m*s) → Fin 2) (Fin 2 → Fin (Fintype.card (sliceData H m N s))) R :=
  Matrix.of fun i j =>
    let y := sliceCoords H m N s (i,j)
    M (y.1, y.2.1) y.2.2

noncomputable def stationTensor [Field F] (t : ℕ)
    (M : Matrix (sliceWords m s × sliceEndpoint H m N s) (sliceEndpoint H m N s) F)
    (ij : StationStreams (m*s) (Fintype.card (sliceData H m N s)) t) : F :=
  pathTensor (stationMatrix M) ij.1 ij.2

theorem stationTensor_reindex [Field F]
    (M : Matrix (sliceWords m s × sliceEndpoint H m N s) (sliceEndpoint H m N s) F)
    (ij : StationStreams (m*s) (Fintype.card (sliceData H m N s)) t) :
    stationTensor t M ij =
      pathTensor M ((sliceStreams H m N s t).symm ij).1 ((sliceStreams H m N s t).symm ij).2 :=
  rfl

theorem station_matrix_site [Field F] [NumberField F]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (M : Matrix (sliceWords m s × sliceEndpoint H m N s) (sliceEndpoint H m N s) F)
    (σ : F →ₐ[ℚ] ℂ) (coord : (sliceWords m s × sliceEndpoint H m N s) →
      sliceEndpoint H m N s → Z →L[ℂ] ℂ) (X : Z)
    (h : ∀ i j, σ (M i j) = coord i j X)
    (r : Fin t → Fin 3 → Fin (m*s) → Fin 2)
    (c : Fin t → Fin 2 → Fin (Fintype.card (sliceData H m N s))) :
    σ (stationTensor t M (r,c)) = ∏ k : Fin t, stationRead coord (r k) (c k) X := by
  simp only [stationTensor, pathTensor, Matrix.of_apply, map_prod]
  exact Finset.prod_congr rfl fun _ _ => h _ _

theorem station_matrix_inputs [Field F] [NormedField K]
    (σ : F →+* K) (x : V → K) {B δ : ℝ} {d : ℕ}
    (endpoint : Matrix (sliceWords m s × sliceEndpoint H m N s) (sliceEndpoint H m N s) F)
    (term : Matrix (sliceWords m s × sliceEndpoint H m N s) (sliceEndpoint H m N s)
      (MvPolynomial V F))
    (deg : ∀ i j, (MvPolynomial.map σ (term i j)).totalDegree ≤ d)
    (hend : ∀ i j, localPair B δ (σ (endpoint i j)) (eval x (MvPolynomial.map σ (term i j)))) :
    let E := (stationMatrix endpoint).map σ
    let terminal := (stationMatrix term).map (MvPolynomial.map σ)
    (∀ i j, (terminal i j).totalDegree ≤ d) ∧
    (∀ i j, localPair B δ (E i j) (eval x (terminal i j))) ∧
    (∀ ij, σ (stationTensor t endpoint ij) = pathTensor E ij.1 ij.2) ∧
    ∀ z : V → F, ∀ ij, σ (stationTensor t (term.map (eval z)) ij) =
      pathTensor (terminal.map (eval (fun u => σ (z u)))) ij.1 ij.2 := by
  intro E terminal
  refine ⟨fun _ _ => deg _ _, fun _ _ => hend _ _, ?_, ?_⟩
  · intro ij
    simp only [stationTensor, pathTensor, Matrix.of_apply, E, Matrix.map_apply, map_prod]
  · intro z ij
    simp only [stationTensor, pathTensor, Matrix.of_apply, terminal, Matrix.map_apply,
      stationMatrix, map_prod]
    exact Finset.prod_congr rfl fun _ _ => pathEvalMap σ z _

end Q484.Quant

