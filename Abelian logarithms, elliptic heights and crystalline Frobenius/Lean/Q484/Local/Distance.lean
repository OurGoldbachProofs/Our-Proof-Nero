import Q484.Local.Separation

namespace Q484.Local

variable {K ι κ σ : Type*} [NormedField K]
    (R : Subring K) (hR : ∀ a : R, ‖(a : K)‖ ≤ 1)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)

/-- Corpet, arXiv:1309.7237, p. 4, on a subring of the valuation ring. -/
def reductionIdeal (ε : ℝ) (hε : 0 < ε) : Ideal R where
  carrier := {a | ‖(a : K)‖ < ε}
  zero_mem' := by simpa using hε
  add_mem' := by
    intro a b ha hb
    exact (ultra (a : K) (b : K)).trans_lt (max_lt ha hb)
  smul_mem' := by
    intro a b hb
    change ‖(a : K) * (b : K)‖ < ε
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hR a)).trans_lt hb

/-- Include the top endpoint to take the infimum in [0,1] even when
the point does not reduce into the hyperplane for any admissible ε. -/
noncomputable def hyperplaneDistance (a : R) : ℝ :=
  sInf (insert (1 : ℝ) {ε : ℝ | ∃ hε : 0 < ε, ε ≤ 1 ∧
    Ideal.Quotient.mk (reductionIdeal R hR ultra ε hε) a = 0})

theorem hyperplaneDistance_eq (a : R) :
    hyperplaneDistance R hR ultra a = ‖(a : K)‖ := by
  let S := insert (1 : ℝ) {ε : ℝ | ∃ hε : 0 < ε, ε ≤ 1 ∧
    Ideal.Quotient.mk (reductionIdeal R hR ultra ε hε) a = 0}
  have lb : ∀ b ∈ S, ‖(a : K)‖ ≤ b := by
    rintro b (rfl | ⟨hb, _, hz⟩)
    · exact hR a
    · exact le_of_lt (show ‖(a : K)‖ < b from Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have bd : BddBelow S := ⟨‖(a : K)‖, fun {_} hb => lb _ hb⟩
  have top : (1 : ℝ) ∈ S := Set.mem_insert _ _
  change sInf S = _
  refine le_antisymm ?_ (le_csInf ⟨1, top⟩ lb)
  by_contra! ht
  obtain ⟨b, hb, hb'⟩ := exists_between ht
  have hp := (norm_nonneg _).trans_lt hb
  have hm : b ∈ S := by
    refine Or.inr ⟨hp, hb'.le.trans (csInf_le bd top), Ideal.Quotient.eq_zero_iff_mem.mpr ?_⟩
    exact hb
  exact hb'.not_ge (csInf_le bd hm)

/-- In the maximal-coordinate chart j the hyperplane equation is Xᵢ/Xⱼ.
The resulting formula is unchanged by rescaling homogeneous coordinates. -/
theorem projective_distance_eq (X : ι → K) (i j : ι) (a : R)
    (ha : (a : K) = X i / X j) :
    hyperplaneDistance R hR ultra a = ‖X i‖ / ‖X j‖ := by
  rw [hyperplaneDistance_eq, ha, norm_div]

theorem distance_shift_separation
    (X : ι → R) (Z : σ → ι → K) (i : ι)
    (s : Finset κ) (coeff : σ → ι → κ → K) (disp : σ → κ → K)
    {C δ c : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ δ) (small : C * δ < c)
    (sep : c ≤ hyperplaneDistance R hR ultra (X i))
    (hz : ∀ t, ∃ j, ‖Z t j‖ = 1)
    (hc : ∀ t j k, ‖coeff t j k‖ ≤ C)
    (hy : ∀ t k, ‖disp t k‖ ≤ δ)
    (cross : ∀ t j, (X i : K) * Z t j - (X j : K) * Z t i =
      ∑ k ∈ s, coeff t j k * disp t k) :
    ∀ t, c ≤ ‖Z t i‖ ∧ Z t i ≠ 0 := by
  rw [hyperplaneDistance_eq] at sep
  exact normalized_shift_separation ultra (fun j => (X j : K)) Z i s coeff disp
    hC hd small sep (fun j => hR (X j)) hz hc hy cross

end Q484.Local
