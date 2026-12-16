import Q484.HeightGrid.MarkSum
namespace Q484.HeightGrid
open MvPolynomial
open scoped Classical
noncomputable section
variable {I J F K X Y Z T U : Type} [Field F] [NormedField K] [Fintype Y]

def MarkSeries.matrixMul (P : X → Y → MarkSeries I J F T)
    (Q : Y → Z → MarkSeries I J F U) (i : X) (j : Z) :
    MarkSeries I J F (Σ _ : Y, Σ _ : ℕ, T × U) :=
  MarkSeries.sum (T := fun _ : Y => Σ _ : ℕ, T × U) Finset.univ
    fun y => (P i y).multiply (Q y j)

theorem MarkSeries.matrixMul_hasSum [CompleteSpace K] [IsUltrametricDist K]
    (P : X → Y → MarkSeries I J F T) (Q : Y → Z → MarkSeries I J F U)
    (c : I → F) (φ : MvPolynomial (MarkParam I J) F →+* K)
    (M : Matrix X Y K) (N : Matrix Y Z K) {A B : ℝ}
    (hp : ∀ i y, HasSum (fun h => φ ((P i y).layer c h)) (M i y))
    (hq : ∀ y j, HasSum (fun h => φ ((Q y j).layer c h)) (N y j))
    (hP : ∀ i y h, ‖φ ((P i y).layer c h)‖ ≤ A * (1/2 : ℝ)^h)
    (hQ : ∀ y j h, ‖φ ((Q y j).layer c h)‖ ≤ B * (1/2 : ℝ)^h)
    (i : X) (j : Z) :
    HasSum (fun h => φ ((MarkSeries.matrixMul P Q i j).layer c h)) ((M*N) i j) := by
  rw [Matrix.mul_apply]
  unfold MarkSeries.matrixMul
  apply MarkSeries.sum_hasSum
  intro y _
  exact (MarkSeries.multiply_sum _ _ c φ (hp i y) (hq y j) (hP i y) (hQ y j)).1

theorem MarkSeries.matrixMul_degree (P : X → Y → MarkSeries I J F T)
    (Q : Y → Z → MarkSeries I J F U) {cut p q : ℕ}
    (hp : ∀ i y h, h ≤ cut → ∀ t ∈ (P i y).terms h, ((P i y).jet h t).totalDegree ≤ p)
    (hq : ∀ y j h, h ≤ cut → ∀ t ∈ (Q y j).terms h, ((Q y j).jet h t).totalDegree ≤ q)
    (i : X) (j : Z) (h : ℕ) (hh : h ≤ cut) :
    ∀ t ∈ (MarkSeries.matrixMul P Q i j).terms h,
      ((MarkSeries.matrixMul P Q i j).jet h t).totalDegree ≤ p+q := by
  unfold MarkSeries.matrixMul
  apply MarkSeries.sum_degree
  exact fun y _ => MarkSeries.multiply_degree _ _ hh (hp i y) (hq y j)

theorem MarkSeries.matrixMul_gauss (P : X → Y → MarkSeries I J F T)
    (Q : Y → Z → MarkSeries I J F U) (φ : MvPolynomial (MarkParam I J) F →+* K)
    (R : MarkParam I J → ℝ) (hR : ∀ i, 0 ≤ R i) {A B : ℝ}
    (hp : ∀ i y h, ∀ t ∈ (P i y).terms h,
      ‖φ ((P i y).jet h t)‖ * ∏ l, R ((P i y).index h t l) ≤ A)
    (hq : ∀ y j h, ∀ t ∈ (Q y j).terms h,
      ‖φ ((Q y j).jet h t)‖ * ∏ l, R ((Q y j).index h t l) ≤ B)
    (i : X) (j : Z) (h : ℕ) :
    ∀ t ∈ (MarkSeries.matrixMul P Q i j).terms h,
      ‖φ ((MarkSeries.matrixMul P Q i j).jet h t)‖ *
        ∏ l, R ((MarkSeries.matrixMul P Q i j).index h t l) ≤ A*B := by
  unfold MarkSeries.matrixMul
  apply MarkSeries.sum_gauss
  exact fun y _ => MarkSeries.multiply_gauss _ _ φ R hR (hp i y) (hq y j) h

theorem MarkSeries.matrixMul_integral [NumberField F]
    (P : X → Y → MarkSeries I J F T) (Q : Y → Z → MarkSeries I J F U)
    {c : I → F} {base N factor cut d e p q : ℕ}
    (hp : ∀ i y, (P i y).layerIntegral c base N factor cut d p)
    (hq : ∀ y j, (Q y j).layerIntegral c base N factor cut e q)
    (i : X) (j : Z) :
    (MarkSeries.matrixMul P Q i j).layerIntegral c base N factor cut (d+e) (p+q) := by
  unfold MarkSeries.matrixMul
  apply MarkSeries.layerIntegral.sum
  exact fun y _ => (hp i y).multiply (hq y j)

end
end Q484.HeightGrid
