import Q484.Mixed.LayerProduct

namespace Q484.Mixed
noncomputable section

variable {α V F L : Type*} [Field F] [NormedField L] [CompleteSpace L]
  [IsUltrametricDist L] (S : Finset α) (P : α → ℕ → MvPolynomial V F)

def seriesProduct (h : ℕ) : MvPolynomial V F :=
  PowerSeries.coeff h (∏ i ∈ S, PowerSeries.mk (P i))

@[simp] theorem seriesProduct_empty (h : ℕ) :
    seriesProduct ∅ P h = if h = 0 then 1 else 0 := by
  rw [seriesProduct, Finset.prod_empty, PowerSeries.coeff_one]

theorem seriesProduct_insert [DecidableEq α] {i : α} (hi : i ∉ S) :
    seriesProduct (insert i S) P = layerProduct (P i) (seriesProduct S P) := by
  funext h
  rw [seriesProduct, Finset.prod_insert hi, PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
    PowerSeries.coeff a (PowerSeries.mk (P i)) *
      PowerSeries.coeff b (∏ j ∈ S, PowerSeries.mk (P j)))]
  simp only [PowerSeries.coeff_mk, layerProduct, seriesProduct]

theorem seriesProduct_degree (hP : ∀ i ∈ S, ∀ h, (P i h).totalDegree ≤ h) (h : ℕ) :
    (seriesProduct S P h).totalDegree ≤ h := by
  classical
  induction S using Finset.induction_on generalizing h with
  | empty => rw [seriesProduct_empty]; split <;> simp
  | @insert i S hi ih =>
    rw [seriesProduct_insert S P hi]
    exact layerProduct_degree _ _ 0 (hP i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hP j (Finset.mem_insert_of_mem hj))) h

theorem seriesProduct_hasSum (φ : MvPolynomial V F →+* L) (a : α → L) (A : α → ℝ)
    (hs : ∀ i ∈ S, HasSum (fun h => φ (P i h)) (a i))
    (hb : ∀ i ∈ S, ∀ h : ℕ, ‖φ (P i h)‖ ≤ A i * (1 / 2 : ℝ) ^ h) :
    HasSum (fun h => φ (seriesProduct S P h)) (∏ i ∈ S, a i) ∧
    ∀ h : ℕ, ‖φ (seriesProduct S P h)‖ ≤ (∏ i ∈ S, A i) * (1 / 2 : ℝ) ^ h := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    constructor
    · refine (hasSum_ite_eq (0 : ℕ) (1 : L)).congr_fun ?_
      intro h
      by_cases hh : h = 0
      · simp [hh]
      · simp [hh]
    · intro h
      by_cases hh : h = 0
      · simp [hh]
      · rw [seriesProduct_empty, ite_eq_right hh, map_zero, norm_zero]
        positivity
  | @insert i S hi ih =>
    obtain ⟨hs', hb'⟩ := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    rw [seriesProduct_insert S P hi, Finset.prod_insert hi, Finset.prod_insert hi]
    exact layerProduct_hasSum φ _ _ (hs i (Finset.mem_insert_self _ _)) hs'
      (hb i (Finset.mem_insert_self _ _)) hb'

theorem seriesProduct_sum [DecidableEq α] (h : ℕ) :
    seriesProduct S P h =
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset ↥S) h, ∏ i : ↥S, P i (k i) := by
  classical
  rw [seriesProduct, ← Finset.prod_attach S (fun i => PowerSeries.mk (P i))]
  change PowerSeries.coeff h (∏ i : ↥S, PowerSeries.mk (P i)) = _
  rw [PowerSeries.coeff_prod]
  refine Finset.sum_bij (fun k _ => (k : ↥S → ℕ)) ?_ ?_ ?_ ?_
  · intro k hk
    simpa [Finset.mem_piAntidiag] using (Finset.mem_finsuppAntidiag.mp hk).1
  · intro k _ l _ hkl
    exact DFunLike.coe_injective hkl
  · intro k hk
    refine ⟨Finsupp.equivFunOnFinite.symm k, ?_, ?_⟩
    · simpa [Finset.mem_finsuppAntidiag, Finset.mem_piAntidiag] using hk
    · exact Finsupp.equivFunOnFinite.apply_symm_apply k
  · intro k _
    simp only [PowerSeries.coeff_mk]

end
end Q484.Mixed
