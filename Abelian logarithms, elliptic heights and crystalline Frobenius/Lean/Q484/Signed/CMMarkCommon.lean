import Q484.HeightGrid.MarkCombine

namespace Q484.Signed
open Q484.HeightGrid
variable {I T F V X Y L : Type} [Field F] [NumberField F]
    {K : V → Type} [∀ v, NormedField (K v)]
    [∀ v, CompleteSpace (K v)] [∀ v, IsUltrametricDist (K v)]

def CMCommonExpansion (c : I → F) (φ : ∀ v, MvPolynomial (MarkParam I T) F →+* K v)
    (base N factor cut d j : ℕ) (A : V → ℝ) (M : ∀ v, Matrix X Y (K v)) : Prop :=
  ∃ Z : Type, ∃ W : X → Y → MarkSeries I T F Z,
    (∀ v i j, HasSum (fun h => φ v ((W i j).layer c h)) (M v i j)) ∧
    (∀ v i j h, ‖φ v ((W i j).layer c h)‖ ≤ A v * (1/2 : ℝ)^h) ∧
    (∀ i j h, h ≤ cut → ∀ b ∈ (W i j).terms h, ((W i j).jet h b).totalDegree ≤ d) ∧
    (∀ i k, (W i k).layerIntegral c base N factor cut d j)

variable {c : I → F} {φ : ∀ v, MvPolynomial (MarkParam I T) F →+* K v}
    {base N factor cut d e p q : ℕ} {A B : V → ℝ}

theorem CMCommonExpansion.mul [Fintype X] {Z : Type} {M : ∀ v, Matrix Z X (K v)}
    {D : ∀ v, Matrix X Y (K v)}
    (hp : CMCommonExpansion c φ base N factor cut d p A M)
    (hq : CMCommonExpansion c φ base N factor cut e q B D)
    (hA : ∀ v, 0 ≤ A v) (hB : ∀ v, 0 ≤ B v) :
    CMCommonExpansion c φ base N factor cut (d+e) (p+q) (fun v => A v * B v)
      (fun v => M v * D v) := by
  classical
  obtain ⟨Z₁,P,hp,hP,hd,hi⟩ := hp
  obtain ⟨Z₂,Q,hq,hQ,hd',hi'⟩ := hq
  refine ⟨_,MarkSeries.matrixMul P Q,fun v =>
    MarkSeries.matrixMul_hasSum P Q c (φ v) (M v) (D v) (hp v) (hq v) (hP v) (hQ v),?_,
    MarkSeries.matrixMul_degree P Q hd hd',MarkSeries.matrixMul_integral P Q hi hi'⟩
  intro v i j h
  unfold MarkSeries.matrixMul
  rw [MarkSeries.sum_layer,map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (mul_nonneg (hA v) (hB v)) (by positivity)) ?_
  intro y _
  exact (MarkSeries.multiply_sum (P i y) (Q y j) c (φ v) (hp v i y) (hq v y j)
    (hP v i y) (hQ v y j)).2 h

theorem CMCommonExpansion.sum {M : L → ∀ v, Matrix X Y (K v)} (s : Finset L)
    (hp : ∀ l, CMCommonExpansion c φ base N factor cut d p A (M l))
    (hA : ∀ v, 0 ≤ A v) :
    CMCommonExpansion c φ base N factor cut d p A (fun v => ∑ l ∈ s, M l v) := by
  classical
  choose Z P hs hP hd hi using hp
  refine ⟨Σ l, Z l,fun i j => MarkSeries.sum (T := Z) s (fun l => P l i j),?_,?_,?_,?_⟩
  · intro v i j
    simpa only [Matrix.sum_apply] using
      (MarkSeries.sum_hasSum (T := Z) s (fun l => P l i j) c (φ v)
        (fun l => M l v i j) (fun l _ => hs l v i j))
  · intro v i j h
    rw [MarkSeries.sum_layer,map_sum]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg (hA v) (by positivity)) (fun l _ => hP l v i j h)
  · intro i j h hh
    exact MarkSeries.sum_degree _ _ (fun l _ => hd l i j h hh)
  · intro i j
    exact MarkSeries.layerIntegral.sum _ _ (fun l _ => hi l i j)

end Q484.Signed
