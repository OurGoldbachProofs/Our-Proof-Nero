import Q484.HeightGrid.SeriesInverse

namespace Q484.HeightGrid
open MvPolynomial
variable {F I J K : Type} [Field F] [NormedField K]

/-- At a fixed torsion row the order n+1 jet contains n factors of
the x-coordinate and n+1 copies of the marked reciprocal. -/
noncomputable def inverseMark (J : Type) (i : I) (X₀ : F) : MarkSeries I J F Unit where
  terms h := if h = 0 then ∅ else {()}
  jet h _ := C (-(X₀ ^ (h - 1)))
  index _ _ _ := .inr i

theorem inverseMark_cut (i : I) (X₀ : F) (c : I → F) (σ : F →+* K)
    (x : MarkParam I J → K) (A : ℕ) :
    eval x (MvPolynomial.map σ (jetCut ((inverseMark J i X₀).layer c) A)) =
      ∑ n ∈ Finset.range A, -(σ (c i) ^ (n + 1) * σ X₀ ^ n) := by
  induction A with
  | zero => simp [jetCut, MarkSeries.layer, markedLayer, inverseMark]
  | succ A ih =>
    unfold jetCut at *
    rw [Finset.sum_range_succ, map_add, map_add, ih, Finset.sum_range_succ]
    simp [MarkSeries.layer, markedLayer, inverseMark, smallCoordinate, mul_comm]

theorem inverseMark_error (i : I) (X₀ : F) (c : I → F) (σ : F →+* K)
    (x : MarkParam I J → K) (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (hc : σ (c i) ≠ 0) {gain m P : ℝ} (hg : 0 < gain) (hp : 0 ≤ P) (hm : m ≤ P)
    (small : ‖σ (c i)‖ ≤ (2 : ℝ)^m * (2 : ℝ)^(-gain))
    (radius : ‖σ (c i) * σ X₀‖ ≤ (2 : ℝ)^(-gain)) :
    ‖(σ X₀ - (σ (c i))⁻¹)⁻¹ -
      eval x (MvPolynomial.map σ (jetCut ((inverseMark J i X₀).layer c)
        (seriesCutOrder gain P)))‖ ≤ (2 : ℝ)^(-40 * P) := by
  rw [inverseMark_cut]
  exact inverseLayer_budget ultra _ _ hc hg hp hm small radius

theorem inverseMark_sum [CompleteSpace K] (i : I) (X₀ : F) (c : I → F)
    (σ : F →+* K) (x : MarkParam I J → K) (hc : σ (c i) ≠ 0)
    (radius : ‖σ (c i) * σ X₀‖ < 1) :
    HasSum (fun n => eval x (MvPolynomial.map σ ((inverseMark J i X₀).layer c n)))
      (σ X₀ - (σ (c i))⁻¹)⁻¹ := by
  apply (hasSum_nat_add_iff' 1).mp
  simpa [MarkSeries.layer, markedLayer, inverseMark, smallCoordinate, mul_comm]
    using inverseLayer_sum (σ X₀) (σ (c i)) hc radius

end Q484.HeightGrid
