import Q484.HeightGrid.SeriesCut
import Q484.Mixed.LayerProduct

namespace Q484.HeightGrid
open MvPolynomial
noncomputable section
open scoped Classical
variable {I J T U F K : Type} [Field F] [NormedField K]

def MarkSeries.multiply (P : MarkSeries I J F T) (Q : MarkSeries I J F U) :
    MarkSeries I J F (Σ _ : ℕ, T × U) where
  terms h := (Finset.range (h+1)).sigma fun a => (P.terms a) ×ˢ (Q.terms (h-a))
  jet h b := P.jet b.1 b.2.1 * Q.jet (h-b.1) b.2.2
  index h b j :=
    if hj : j.val < b.1 then P.index b.1 b.2.1 ⟨j.val,hj⟩
    else Q.index (h-b.1) b.2.2 ⟨j.val-b.1, by omega⟩

theorem MarkSeries.multiply_prod (P : MarkSeries I J F T) (Q : MarkSeries I J F U)
    {M : Type} [CommMonoid M] (f : MarkParam I J → M)
    (h a : ℕ) (ha : a ≤ h) (t : T) (u : U) :
    (∏ j, f ((P.multiply Q).index h ⟨a,t,u⟩ j)) =
    (∏ j, f (P.index a t j)) * ∏ j, f (Q.index (h-a) u j) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [Fin.prod_univ_add]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro j _
    simp [MarkSeries.multiply,j.isLt]
  · rw [Nat.add_sub_cancel_left]
    apply Finset.prod_congr rfl
    intro j _
    simp [MarkSeries.multiply, Nat.not_lt.mpr (Nat.le_add_right a j.val)]
    have aux (n : ℕ) (e : n = b) (hj : j.val < n) :
        f (Q.index n u ⟨j.val,hj⟩) = f (Q.index b u j) := by
      subst n
      rfl
    exact aux _ (Nat.add_sub_cancel_left a b) (by omega)

theorem MarkSeries.multiply_layer (P : MarkSeries I J F T) (Q : MarkSeries I J F U)
    (c : I → F) :
    (P.multiply Q).layer c = Q484.Mixed.layerProduct (P.layer c) (Q.layer c) := by
  funext h
  unfold MarkSeries.layer markedLayer Q484.Mixed.layerProduct
  rw [show (P.multiply Q).terms h =
    (Finset.range (h+1)).sigma (fun a => (P.terms a) ×ˢ (Q.terms (h-a))) from rfl,
    Finset.sum_sigma]
  refine Finset.sum_congr rfl ?_
  intro a ha
  rw [Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro t _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro u _
  rw [P.multiply_prod Q (smallCoordinate c) h a (Nat.le_of_lt_succ (Finset.mem_range.mp ha)) t u]
  exact mul_mul_mul_comm _ _ _ _

theorem MarkSeries.multiply_degree (P : MarkSeries I J F T) (Q : MarkSeries I J F U)
    {h cut p q : ℕ} (hh : h ≤ cut)
    (hp : ∀ i ≤ cut, ∀ t ∈ P.terms i, (P.jet i t).totalDegree ≤ p)
    (hq : ∀ i ≤ cut, ∀ u ∈ Q.terms i, (Q.jet i u).totalDegree ≤ q)
    (b : Σ _ : ℕ, T × U) (hb : b ∈ (P.multiply Q).terms h) :
    ((P.multiply Q).jet h b).totalDegree ≤ p+q := by
  obtain ⟨ha,ht,hu⟩ := (show b.1 ≤ h ∧ b.2.1 ∈ P.terms b.1 ∧ b.2.2 ∈ Q.terms (h-b.1) by
    simpa [MarkSeries.multiply, Nat.lt_succ_iff] using hb)
  exact (totalDegree_mul _ _).trans
    (Nat.add_le_add (hp _ (ha.trans hh) _ ht) (hq _ ((Nat.sub_le _ _).trans hh) _ hu))

theorem MarkSeries.multiply_sum [CompleteSpace K] [IsUltrametricDist K]
    (P : MarkSeries I J F T) (Q : MarkSeries I J F U) (c : I → F)
    (φ : MvPolynomial (MarkParam I J) F →+* K) {x y : K} {A B : ℝ}
    (hp : HasSum (fun i => φ (P.layer c i)) x) (hq : HasSum (fun i => φ (Q.layer c i)) y)
    (hP : ∀ i, ‖φ (P.layer c i)‖ ≤ A * (1/2 : ℝ)^i)
    (hQ : ∀ i, ‖φ (Q.layer c i)‖ ≤ B * (1/2 : ℝ)^i) :
    HasSum (fun h => φ ((P.multiply Q).layer c h)) (x*y) ∧
      ∀ h, ‖φ ((P.multiply Q).layer c h)‖ ≤ A*B*(1/2 : ℝ)^h := by
  rw [P.multiply_layer Q c]
  exact Q484.Mixed.layerProduct_hasSum φ _ _ hp hq hP hQ

end
end Q484.HeightGrid
