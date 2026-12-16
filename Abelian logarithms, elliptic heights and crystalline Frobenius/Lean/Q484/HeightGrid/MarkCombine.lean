import Q484.HeightGrid.MarkWord
namespace Q484.HeightGrid
open MvPolynomial
open scoped Classical
noncomputable section
variable {I J F K X Y L : Type} [Field F] [NumberField F]
    [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    {c : I → F} {φ : MvPolynomial (MarkParam I J) F →+* K} {R : MarkParam I J → ℝ}
    {base N factor cut d e p q : ℕ} {A B : ℝ}

theorem MatrixExpansion.mono {M : Matrix X Y K}
    (hp : MatrixExpansion c φ R base N factor cut d p A M)
    (hd : d ≤ e) (hpq : p ≤ q) (hAB : A ≤ B) :
    MatrixExpansion c φ R base N factor cut e q B M := by
  obtain ⟨T,P,hs,hP,hg,hd',hi⟩ := hp
  refine ⟨T,P,hs,fun i j h => (hP i j h).trans
    (mul_le_mul_of_nonneg_right hAB (by positivity)),
    fun i j h t ht => (hg i j h t ht).trans hAB,
    fun i j h hh t ht => (hd' i j h hh t ht).trans hd,?_⟩
  intro i j h hh t ht
  obtain ⟨orders,k,u,v,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hi i j h hh t ht
  exact ⟨orders,k,u,v,h₁,h₂,h₃.trans hpq,by omega,by omega,h₆⟩

theorem MatrixExpansion.sum {M : L → Matrix X Y K} (s : Finset L)
    (hp : ∀ l, MatrixExpansion c φ R base N factor cut d p A (M l))
    (hA : 0 ≤ A) :
    MatrixExpansion c φ R base N factor cut d p A (∑ l ∈ s, M l) := by
  choose T P hs hP hg hd hi using hp
  refine ⟨Σ l, T l,fun i j => MarkSeries.sum (T := T) s (fun l => P l i j),
    ?_,?_,?_,?_,?_⟩
  · intro i j
    rw [Matrix.sum_apply]
    exact MarkSeries.sum_hasSum _ _ c φ _ (fun l _ => hs l i j)
  · intro i j h
    rw [MarkSeries.sum_layer, map_sum]
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, norm_zero]; positivity
    | @insert y s hy ih =>
      rw [Finset.sum_insert hy]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hP y i j h) ih)
  · intro i j h
    exact MarkSeries.sum_gauss _ _ φ R (fun l _ => hg l i j h)
  · intro i j h hh
    exact MarkSeries.sum_degree _ _ (fun l _ => hd l i j h hh)
  · intro i j
    exact MarkSeries.layerIntegral.sum _ _ (fun l _ => hi l i j)

end
end Q484.HeightGrid
